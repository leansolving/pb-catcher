#!/bin/sh
# Kernel replay of the project modules with leanchecker.
#
# Run after `lake build` and the axiom audit scripts/Axioms.lean (which writes
# the module list), from any directory:
#
#     scripts/replay.sh [LIST]
#
# LIST (default .lake/build/audit_project_modules.txt, or $REPLAY_LIST), the
# directory of .olean files $REPLAY_LIBDIR (default .lake/build/lib/lean) and
# the directory of output files $REPLAY_LOGDIR (default .lake/replay) are
# resolved against the current directory when given, against the repository
# root otherwise. scripts/replay_neg.sh runs this script on fixture directories
# with its own output directories, so .lake/replay keeps the project replay.
#
# The axiom audit reads the declarations of the project as they are stored in
# the .olean files; it does not check that the kernel accepted them (a theorem
# added with `set_option debug.skipKernelTC true` or `addDeclWithoutChecking` is
# stored like any other). This script checks that the Lean kernel accepts each
# stored declaration of the project other than `unsafe` and `partial` ones,
# which leanchecker skips: for each module it runs `leanchecker -v MODULE` in its
# own process, one module after the other, with LEAN_PATH set to the directory
# of .olean files (leanchecker adds the toolchain's lib/lean). leanchecker loads
# the imports of the module from their .olean files and sends every declaration
# of the module's .olean file to the kernel again. A module-system part file
# (MODULE.olean.server, MODULE.olean.private) would be replayed in place of the
# .olean file, so the run fails if the directory contains one (the project has
# no module-system files). The toolchain modules (Init, Std, Lean, ...) are
# taken as given, and leanchecker runs the same kernel as the build, so it is
# not an independent verifier. The replay says nothing about compiler state or
# the precompiled shared library.
#
# Modules: LIST is the list of project modules that scripts/Axioms.lean writes
# once its checks pass, one name per line; the audit counts them as "project
# modules" (38 at present). Every listed module except the root PBCatcher is
# replayed (37 at present). The root only imports the other modules, and
# scripts/Axioms.lean fails unless it declares no constants. It is not passed
# to leanchecker, which reads its argument as a name prefix: the prefix
# PBCatcher selects every `PBCatcher.*` module in one process (that call
# crashed with exit 139). The audit library AxiomAudit (not a project module)
# is replayed as well and reported apart.
#
# The run fails (exit 1) if the listed modules differ from the project .olean
# files of the directory, if the directory has an .olean of another module or
# a module-system part file, if a leanchecker call exits nonzero (124: timeout)
# or replays another set of modules than the one named, or if the number of
# project modules replayed with exit 0 is not the listed number minus one (the
# root). Exit 2: the list is missing, `timeout` is missing, or a directory
# cannot be read. Per-module output: $REPLAY_LOGDIR/<module>.out (overwritten on
# each run).

set -u

# Resolve given paths against the caller's directory before changing to the root.
abspath() {
  case "$1" in
    /*) printf '%s\n' "$1" ;;
    *) printf '%s/%s\n' "$PWD" "$1" ;;
  esac
}
LIST=${1:-${REPLAY_LIST:-}}
if [ -n "$LIST" ]; then LIST=$(abspath "$LIST"); fi
LIBDIR=${REPLAY_LIBDIR:-}
if [ -n "$LIBDIR" ]; then LIBDIR=$(abspath "$LIBDIR"); fi
LOGDIR=${REPLAY_LOGDIR:-}
if [ -n "$LOGDIR" ]; then LOGDIR=$(abspath "$LOGDIR"); fi

cd "$(dirname "$0")/.." || exit 2
LIST=${LIST:-$PWD/.lake/build/audit_project_modules.txt}
LIBDIR=${LIBDIR:-$PWD/.lake/build/lib/lean}
LOGDIR=${LOGDIR:-$PWD/.lake/replay}
TIMEOUT=${REPLAY_TIMEOUT:-1800}
ROOT=PBCatcher

if ! command -v timeout > /dev/null 2>&1; then
  echo "replay: the command 'timeout' is missing (GNU coreutils)" >&2
  exit 2
fi
if [ ! -s "$LIST" ]; then
  echo "replay: module list $LIST is missing or empty; run scripts/Axioms.lean first" >&2
  exit 2
fi
if [ ! -d "$LIBDIR" ]; then
  echo "replay: no directory $LIBDIR" >&2
  exit 2
fi
mkdir -p "$LOGDIR" || exit 2

status=0
fail() {
  echo "replay: FAIL: $*"
  status=1
}

# The modules of the .olean files under LIBDIR.
if ! find "$LIBDIR" -name '*.olean' > "$LOGDIR/oleans_raw.txt"; then
  echo "replay: find failed on $LIBDIR" >&2
  exit 2
fi
sed -e "s|^$LIBDIR/||" -e 's|\.olean$||' -e 's|/|.|g' "$LOGDIR/oleans_raw.txt" |
  LC_ALL=C sort > "$LOGDIR/oleans.txt"
grep -E '^(PBCatcher|PBCatcher\..+|PBCatcherKernel)$' "$LOGDIR/oleans.txt" > "$LOGDIR/oleans_project.txt"
grep -v -E '^(PBCatcher|PBCatcher\..+|PBCatcherKernel|AxiomAudit)$' "$LOGDIR/oleans.txt" > "$LOGDIR/oleans_other.txt"
LC_ALL=C sort -u "$LIST" > "$LOGDIR/listed.txt"

# Module-system part files, which leanchecker replays in place of the .olean.
if ! find "$LIBDIR" \( -name '*.olean.server' -o -name '*.olean.private' \) > "$LOGDIR/parts.txt"; then
  echo "replay: find failed on $LIBDIR" >&2
  exit 2
fi
if [ -s "$LOGDIR/parts.txt" ]; then
  fail "module-system part files, which leanchecker would replay in place of the .olean (the project has none):"
  sed 's/^/    /' "$LOGDIR/parts.txt"
fi
if [ -s "$LOGDIR/oleans_other.txt" ]; then
  fail ".olean files of modules that are neither project modules nor AxiomAudit: $(tr '\n' ' ' < "$LOGDIR/oleans_other.txt")"
fi
if ! diff "$LOGDIR/listed.txt" "$LOGDIR/oleans_project.txt" > "$LOGDIR/listed_vs_oleans.diff"; then
  fail "the modules listed by the audit (<) differ from the project .olean files (>):"
  sed 's/^/    /' "$LOGDIR/listed_vs_oleans.diff"
fi
if ! grep -qx "$ROOT" "$LOGDIR/listed.txt"; then
  fail "the root module $ROOT is not in $LIST"
fi
if ! grep -qx AxiomAudit "$LOGDIR/oleans.txt"; then
  fail "no .olean of AxiomAudit under $LIBDIR"
fi

# Replay one module in its own leanchecker process; ok=1 if it exits 0 and
# replays exactly the module named.
replay_one() {
  m=$1
  ok=0
  t0=$(date +%s)
  timeout "$TIMEOUT" lake env sh -c 'LEAN_PATH="$1" exec leanchecker -v "$2"' replay "$LIBDIR" "$m" \
    < /dev/null > "$LOGDIR/$m.out" 2>&1
  code=$?
  t1=$(date +%s)
  echo "$m exit=$code $((t1 - t0))s"
  sel=$(grep -c '^replaying ' "$LOGDIR/$m.out")
  own=$(grep -cx "replaying $m" "$LOGDIR/$m.out")
  if [ "$code" -eq 124 ]; then
    fail "leanchecker $m timed out after ${TIMEOUT}s"
  elif [ "$code" -ne 0 ]; then
    fail "leanchecker $m exited with $code"
    sed 's/^/    /' "$LOGDIR/$m.out" | head -n 20
  fi
  if [ "$sel" -ne 1 ] || [ "$own" -ne 1 ]; then
    fail "leanchecker $m replayed $sel modules, expected exactly $m"
  fi
  if [ "$code" -eq 0 ] && [ "$sel" -eq 1 ] && [ "$own" -eq 1 ]; then
    ok=1
  fi
}

start=$(date +%s)
n=0
while IFS= read -r m; do
  if [ "$m" = "$ROOT" ]; then
    continue
  fi
  replay_one "$m"
  n=$((n + ok))
done < "$LOGDIR/listed.txt"
replay_one AxiomAudit
end=$(date +%s)

listed=$(wc -l < "$LOGDIR/listed.txt" | tr -d ' ')
if [ "$n" -ne $((listed - 1)) ]; then
  fail "$n project modules replayed with exit 0, expected $((listed - 1)) (the $listed listed minus the root $ROOT)"
fi
echo "replay: $n project modules replayed with exit 0, $listed listed by the audit, expected $((listed - 1)) (all but the import-only root $ROOT); also AxiomAudit; total $((end - start))s"
if [ "$status" -eq 0 ]; then
  echo "replay: OK"
else
  echo "replay: FAILED"
fi
exit "$status"
