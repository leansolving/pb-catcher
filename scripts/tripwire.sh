#!/bin/sh
# Grep tripwire over the project sources for meta code that can change the
# environment, compiler state or kernel checking, 20 fixed strings: run_meta,
# run_cmd, run_elab, modifyEnv, setEnv, initialize, [init, builtin_init,
# ", init ", [export, ", export ", "[implemented_by ", ", implemented_by ",
# "[extern ", ", extern ", register_option, register_builtin_option,
# skipKernelTC, addDeclWithoutChecking, and "unsafe " (with a space). No pattern
# contains another (builtin_initialize, @[init and @[export are matched by
# initialize, [init and [export). The implemented_by and
# extern patterns end with a space, since the doc comments of the project name
# `@[implemented_by]` and `@[extern]`; `@[extern]` without arguments is not seen.
#
#     scripts/tripwire.sh
#
# Scans the .lean files under PBCatcher/ and the root files PBCatcher.lean and
# PBCatcherKernel.lean (not scripts/). It detects a first use of a pattern,
# written out in the source; it is not a guarantee: it does not see macros that
# expand to one (other than register_option and register_builtin_option, which
# are patterns), spellings that the patterns miss, or code built at elaboration
# time. The checks are the
# axiom audit scripts/Axioms.lean and the kernel replay scripts/replay.sh; a hit
# here asks for a review of the new code (and an update of this script).
#
# Positive controls: every pattern must hit scripts/fixtures/tripwire_positive.txt
# through the same scan, and the scan must see the project sources (the word
# "theorem" occurs in them). Exit 1 on a hit or a missed positive control;
# exit 2 if find or grep fails. Output files: .lake/tripwire/ (overwritten on
# each run).

set -u
cd "$(dirname "$0")/.." || exit 2

OUT=.lake/tripwire
FIXTURE=scripts/fixtures/tripwire_positive.txt
mkdir -p "$OUT" || exit 2

# NUL-delimited file lists
if ! find PBCatcher -name '*.lean' -type f -print0 > "$OUT/files0"; then
  echo "tripwire: find failed" >&2
  exit 2
fi
printf '%s\0' PBCatcher.lean PBCatcherKernel.lean >> "$OUT/files0"
printf '%s\0' "$FIXTURE" > "$OUT/fixture0"
printf '%s\n' run_meta run_cmd run_elab modifyEnv setEnv initialize \
  '[init' builtin_init ', init ' \
  '[export' ', export ' '[implemented_by ' ', implemented_by ' '[extern ' \
  ', extern ' register_option register_builtin_option skipKernelTC \
  addDeclWithoutChecking 'unsafe ' > "$OUT/patterns.txt"

status=0
fail() {
  echo "tripwire: FAIL: $*"
  status=1
}

# scan LIST PATTERN HITS: the lines of the files named in the NUL-delimited LIST
# that contain the fixed string PATTERN. grep exits 0 (match) or 1 (no match) on
# success; any other status of a grep call, or of xargs, ends the run with exit 2.
scan() {
  xargs -0 sh -c 'p=$1; shift; grep -H -n -F -e "$p" -- "$@"; s=$?; [ "$s" -le 1 ] || exit 2' \
    tripwire "$2" < "$1" > "$3" 2>> "$OUT/errors.txt"
  st=$?
  if [ "$st" -ne 0 ]; then
    echo "tripwire: grep failed on '$2' (xargs status $st):" >&2
    sed 's/^/    /' "$OUT/errors.txt" >&2
    exit 2
  fi
}

: > "$OUT/errors.txt"
nfiles=$(tr -cd '\000' < "$OUT/files0" | wc -c | tr -d ' ')
scan "$OUT/files0" 'theorem' "$OUT/theorem_hits.txt"
ntheorem=$(wc -l < "$OUT/theorem_hits.txt" | tr -d ' ')
echo "tripwire: $nfiles project files, $ntheorem lines with 'theorem' (data control)"
if [ "$ntheorem" -eq 0 ]; then
  fail "the scan sees no project source"
fi

while IFS= read -r p; do
  scan "$OUT/files0" "$p" "$OUT/hits.txt"
  scan "$OUT/fixture0" "$p" "$OUT/fixture_hits.txt"
  n=$(wc -l < "$OUT/hits.txt" | tr -d ' ')
  f=$(wc -l < "$OUT/fixture_hits.txt" | tr -d ' ')
  echo "tripwire: '$p': $n hits in the project, $f in the positive control"
  if [ "$f" -eq 0 ]; then
    fail "the positive control does not hit '$p'"
  fi
  if [ "$n" -ne 0 ]; then
    fail "'$p' occurs in the project sources:"
    sed 's/^/    /' "$OUT/hits.txt"
  fi
done < "$OUT/patterns.txt"

if [ -s "$OUT/errors.txt" ]; then
  fail "grep errors:"
  sed 's/^/    /' "$OUT/errors.txt"
fi
if [ "$status" -eq 0 ]; then
  echo "tripwire: OK (no pattern in the project sources)"
else
  echo "tripwire: FAILED"
fi
exit "$status"
