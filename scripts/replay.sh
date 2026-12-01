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
# stored like any other). This script rejects stored declarations of the
# project that the Lean kernel does not accept (other than `unsafe` and `partial`
# ones, which leanchecker skips): for each module it runs `leanchecker -v MODULE` in its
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
# Since leanchecker reads its argument as a name prefix, a module `PBCatcher.X`
# beside a module `PBCatcher.X.Y` would select both and fail the count below.
#
# The run fails (exit 1) if the listed modules differ from the project .olean
# files of the directory, if the directory has an .olean of another module or
# a module-system part file, if the root module is not in the list, if the
# directory has no .olean of AxiomAudit, if a leanchecker call exits nonzero
# (124: timeout) or replays another set of modules than the one named, or if
# the number of project modules replayed with exit 0 is not the listed number
# minus one (the root). Exit 2: the list is missing, `timeout` is missing, or a directory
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
LIBDIR=${LIBDIR%/}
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
fatal() {
  echo "replay: $*" >&2
  exit 2
}
# grep_ok STATUS: grep's exit status 0 (match) or 1 (no match) is fine, any other is fatal.
grep_ok() {
  [ "$1" -le 1 ] || fatal "grep failed (status $1)"
}

# The modules of the .olean files under LIBDIR, enumerated relative to LIBDIR
# (no directory name enters a pattern), one status-checked stage at a time.
(cd "$LIBDIR" && find . -name '*.olean') > "$LOGDIR/oleans_raw.txt" || fatal "find failed on $LIBDIR"
sed -e 's|^\./||' -e 's|\.olean$||' -e 's|/|.|g' "$LOGDIR/oleans_raw.txt" > "$LOGDIR/oleans_names.txt" ||
  fatal "sed failed"
LC_ALL=C sort "$LOGDIR/oleans_names.txt" > "$LOGDIR/oleans.txt" || fatal "sort failed"
grep -E '^(PBCatcher|PBCatcher\..+|PBCatcherKernel)$' "$LOGDIR/oleans.txt" > "$LOGDIR/oleans_project.txt"
grep_ok $?
grep -v -E '^(PBCatcher|PBCatcher\..+|PBCatcherKernel|AxiomAudit)$' "$LOGDIR/oleans.txt" > "$LOGDIR/oleans_other.txt"
grep_ok $?
LC_ALL=C sort -u "$LIST" > "$LOGDIR/listed.txt" || fatal "sort failed on $LIST"

# Module-system part files, which leanchecker replays in place of the .olean.
(cd "$LIBDIR" && find . \( -name '*.olean.server' -o -name '*.olean.private' \)) > "$LOGDIR/parts.txt" ||
  fatal "find failed on $LIBDIR"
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
grep -Fqx "$ROOT" "$LOGDIR/listed.txt"
gs=$?
grep_ok "$gs"
if [ "$gs" -ne 0 ]; then
  fail "the root module $ROOT is not in $LIST"
fi
grep -Fqx AxiomAudit "$LOGDIR/oleans.txt"
gs=$?
grep_ok "$gs"
if [ "$gs" -ne 0 ]; then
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
  grep_ok $?
  own=$(grep -Fxc "replaying $m" "$LOGDIR/$m.out")
  grep_ok $?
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
