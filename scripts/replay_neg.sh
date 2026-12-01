#!/bin/sh
# Negative and positive controls of the kernel replay scripts/replay.sh.
#
# Run from any directory after `lake build`:
#
#     scripts/replay_neg.sh
#
# Builds six fixture directories of .olean files under .lake/replay_neg/, each
# laid out like the project build (an import-only root PBCatcher.olean, a copy
# of AxiomAudit.olean, one module PBCatcher.<Fixture>) except as stated per case
# ((d) has an extra Foreign.olean, (f) has no root PBCatcher.olean, (b) has a
# part file), with a module list, and runs scripts/replay.sh itself on each (REPLAY_LIBDIR and the list argument):
#
#   (a) forged: scripts/fixtures/ReplayNegFixture.lean, a theorem with a false
#       statement added with the kernel check switched off and an honest theorem
#       that uses it (no check of the axiom audit rejects them); replay.sh must
#       exit 1 because leanchecker exits 1 on the module, and its leanchecker
#       log of the module must report the kernel type mismatch;
#   (b) planted: the forged module plus the honest module of
#       scripts/fixtures/ReplayPosFixture.lean planted next to it as the
#       module-system part file .olean.server, which leanchecker replays in place
#       of the .olean; replay.sh must exit 1 because of the part file;
#   (c) honest: the honest module alone; replay.sh must exit 0;
#   (d) foreign: the honest directory plus a copy of the honest module's .olean
#       under the name Foreign.olean (a module that is neither a project module
#       nor AxiomAudit); replay.sh must exit 1 and name Foreign;
#   (e) unlisted: the honest directory with a list that leaves out the project
#       module PBCatcher.ReplayPosFixture; replay.sh must exit 1 because the
#       listed modules differ from the project .olean files;
#   (f) noroot: the honest directory without the root PBCatcher.olean and a list
#       without the root PBCatcher (list and .olean files agree); replay.sh must
#       exit 1 because the root module is not in the list, and must not report
#       a difference between list and .olean files.
#
# It also runs leanchecker directly on the forged module, as replay.sh runs it,
# and requires exit exactly 1 with a kernel type mismatch for the forged
# declaration (exit 139 or any other code fails the control), and reports what
# leanchecker alone says on the planted directory. Exit 0: every control as
# expected; exit 1 otherwise; exit 2: setup error. The output directory is
# .lake/replay_neg, deleted and created anew on each run (or a fresh subdirectory
# of $REPLAY_NEG_OUT, which is not deleted); replay.sh writes its output for
# the fixture directories to .lake/replay_neg/log_<case>/ (REPLAY_LOGDIR), so
# .lake/replay/ keeps the output of the project replay.

set -u
# Resolve a relative REPLAY_NEG_OUT against the caller's directory before changing to
# the root, as replay.sh does for its paths.
case "${REPLAY_NEG_OUT:-}" in
  ''|/*) ;;
  *) REPLAY_NEG_OUT=$PWD/$REPLAY_NEG_OUT ;;
esac
cd "$(dirname "$0")/.." || exit 2

NEG=scripts/fixtures/ReplayNegFixture.lean
POS=scripts/fixtures/ReplayPosFixture.lean
FORGED=ReplayNegFixture.forged
TIMEOUT=${REPLAY_TIMEOUT:-600}

if ! command -v timeout > /dev/null 2>&1; then
  echo "replay_neg: the command 'timeout' is missing (GNU coreutils)" >&2
  exit 2
fi
# Start from an empty output directory. The default is deleted and created anew; a
# directory given by the caller (REPLAY_NEG_OUT) is not deleted: the run uses a fresh
# subdirectory of it.
if [ -n "${REPLAY_NEG_OUT:-}" ]; then
  mkdir -p "$REPLAY_NEG_OUT" || exit 2
  OUT=$(mktemp -d "$REPLAY_NEG_OUT/run.XXXXXX") || exit 2
else
  OUT=.lake/replay_neg
  rm -rf .lake/replay_neg || exit 2
fi
for d in forged planted honest foreign unlisted noroot; do
  mkdir -p "$OUT/$d/PBCatcher" || exit 2
done

status=0
fail() {
  echo "replay_neg: FAIL: $*"
  status=1
}
# has FILE STRING: FILE contains the fixed string STRING; a grep error is fatal.
has() {
  grep -Fq -e "$2" "$1"
  gs=$?
  if [ "$gs" -gt 1 ]; then
    echo "replay_neg: grep failed on $1 (status $gs)" >&2
    exit 2
  fi
  return "$gs"
}

# compile SOURCE OLEAN LOG: compile a fixture to an .olean file.
compile() {
  timeout "$TIMEOUT" lake env lean --root=scripts/fixtures -o "$2" "$1" < /dev/null > "$3" 2>&1
  c=$?
  echo "compile $1 exit=$c"
  sed 's/^/    /' "$3"
  if [ "$c" -ne 0 ]; then
    fail "$1 does not compile"
    exit 1
  fi
}

compile "$NEG" "$OUT/forged/PBCatcher/ReplayNegFixture.olean" "$OUT/compile_neg.out"
if ! has "$OUT/compile_neg.out" "fixture: $FORGED is a theorem, axioms []" ||
   ! has "$OUT/compile_neg.out" "fixture: ReplayNegFixture.usesForged is a theorem, axioms []"; then
  fail "the forged fixture does not report two theorems without axioms"
fi
compile "$POS" "$OUT/honest/PBCatcher/ReplayPosFixture.olean" "$OUT/compile_pos.out"
printf '%s\n' '-- root of a replay fixture directory (import-only)' |
  timeout "$TIMEOUT" lake env lean --stdin -o "$OUT/PBCatcher.olean" > "$OUT/compile_root.out" 2>&1 ||
  { fail "the root module does not compile"; exit 1; }

for d in forged planted honest foreign unlisted noroot; do
  if [ "$d" != noroot ]; then
    cp "$OUT/PBCatcher.olean" "$OUT/$d/PBCatcher.olean" || exit 2
  fi
  cp .lake/build/lib/lean/AxiomAudit.olean "$OUT/$d/AxiomAudit.olean" || exit 2
done
for d in foreign unlisted noroot; do
  cp "$OUT/honest/PBCatcher/ReplayPosFixture.olean" "$OUT/$d/PBCatcher/ReplayPosFixture.olean" || exit 2
done
cp "$OUT/honest/PBCatcher/ReplayPosFixture.olean" "$OUT/foreign/Foreign.olean" || exit 2
cp "$OUT/forged/PBCatcher/ReplayNegFixture.olean" "$OUT/planted/PBCatcher/ReplayNegFixture.olean" || exit 2
cp "$OUT/honest/PBCatcher/ReplayPosFixture.olean" "$OUT/planted/PBCatcher/ReplayNegFixture.olean.server" || exit 2
printf '%s\n' PBCatcher PBCatcher.ReplayNegFixture > "$OUT/forged.list"
printf '%s\n' PBCatcher PBCatcher.ReplayNegFixture > "$OUT/planted.list"
printf '%s\n' PBCatcher PBCatcher.ReplayPosFixture > "$OUT/honest.list"
printf '%s\n' PBCatcher PBCatcher.ReplayPosFixture > "$OUT/foreign.list"
printf '%s\n' PBCatcher > "$OUT/unlisted.list"
printf '%s\n' PBCatcher.ReplayPosFixture > "$OUT/noroot.list"

# leanchecker DIR MODULE LOG: run leanchecker as replay.sh runs it.
leanchecker_in() {
  timeout "$TIMEOUT" lake env sh -c 'LEAN_PATH="$1" exec leanchecker -v "$2"' replay "$1" "$2" \
    < /dev/null > "$3" 2>&1
}

# Direct check: leanchecker exits exactly 1 on the forged module, naming it.
leanchecker_in "$OUT/forged" PBCatcher.ReplayNegFixture "$OUT/check_forged.out"
e=$?
echo "leanchecker on (a) forged exit=$e"
sed 's/^/    /' "$OUT/check_forged.out"
if [ "$e" -ne 1 ]; then
  fail "leanchecker exited with $e on the forged module, expected exactly 1"
fi
if ! has "$OUT/check_forged.out" "while replaying declaration '$FORGED'" ||
   ! has "$OUT/check_forged.out" "(kernel) declaration type mismatch, '$FORGED'"; then
  fail "no kernel type mismatch reported for $FORGED"
fi

# What leanchecker alone says on the planted directory (information only).
leanchecker_in "$OUT/planted" PBCatcher.ReplayNegFixture "$OUT/check_planted.out"
echo "leanchecker on (b) planted exit=$? (replays the part file; replay.sh rejects the directory)"
sed 's/^/    /' "$OUT/check_planted.out"

# run_replay CASE EXPECTED-EXIT REQUIRED-LINE: scripts/replay.sh on a fixture directory.
run_replay() {
  REPLAY_LIBDIR="$OUT/$1" REPLAY_LOGDIR="$OUT/log_$1" REPLAY_TIMEOUT="$TIMEOUT" \
    sh scripts/replay.sh "$OUT/$1.list" \
    > "$OUT/replay_$1.out" 2>&1
  r=$?
  echo "replay.sh on ($1) exit=$r, expected $2"
  sed 's/^/    /' "$OUT/replay_$1.out"
  if [ "$r" -ne "$2" ]; then
    fail "replay.sh exited with $r on $1, expected $2"
  fi
  if [ -n "$3" ] && ! has "$OUT/replay_$1.out" "$3"; then
    fail "replay.sh on $1 does not report: $3"
  fi
}

run_replay forged 1 "FAIL: leanchecker PBCatcher.ReplayNegFixture exited with 1"
# the reason, in replay.sh's own leanchecker log of the module
if ! has "$OUT/log_forged/PBCatcher.ReplayNegFixture.out" "(kernel) declaration type mismatch, '$FORGED'"; then
  fail "replay.sh on forged: its leanchecker log reports no kernel type mismatch for $FORGED"
fi
run_replay planted 1 "FAIL: module-system part files"
run_replay honest 0 "replay: OK"
run_replay foreign 1 "FAIL: .olean files of modules that are neither project modules nor AxiomAudit: Foreign"
run_replay unlisted 1 "FAIL: the modules listed by the audit (<) differ from the project .olean files (>):"
run_replay noroot 1 "FAIL: the root module PBCatcher is not in "
if has "$OUT/replay_noroot.out" "differ from the project .olean files"; then
  fail "replay.sh on noroot reports a difference between list and .olean files (the case must test the root rule alone)"
fi

if [ "$status" -eq 0 ]; then
  echo "replay_neg: OK (replay.sh rejects with exit 1 (a) forged, (b) planted part file, (d) foreign .olean, (e) unlisted project module, (f) list without the root, and accepts (c) honest; leanchecker exits 1 on the forged module)"
else
  echo "replay_neg: FAILED"
fi
exit "$status"
