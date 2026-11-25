#!/bin/sh
# Grep tripwire over the project sources for meta code that can change the
# environment, compiler state or kernel checking: run_meta, run_cmd, run_elab,
# modifyEnv, setEnv, initialize, builtin_initialize, @[init, [init,
# builtin_init, ", init ", @[export, skipKernelTC, addDeclWithoutChecking, and
# "unsafe " (with a space).
#
#     scripts/tripwire.sh
#
# Scans the .lean files under PBCatcher/ and the root files PBCatcher.lean and
# PBCatcherKernel.lean (not scripts/). It detects a first use of a pattern,
# written out in the source; it is not a guarantee: it does not see macros that
# expand to one (register_option expands to initialize), spellings that the
# patterns miss, or code built at elaboration time. The checks are the
# axiom audit scripts/Axioms.lean and the kernel replay scripts/replay.sh; a hit
# here asks for a review of the new code (and an update of this script).
#
# Positive controls: every pattern must hit scripts/fixtures/tripwire_positive.txt
# through the same scan, and the scan must see the project sources (the word
# "theorem" occurs in them). Exit 1 on a hit, a missed positive control or a
# grep error. Output files: .lake/tripwire/ (overwritten on each run).

set -u
cd "$(dirname "$0")/.." || exit 2

OUT=.lake/tripwire
FIXTURE=scripts/fixtures/tripwire_positive.txt
mkdir -p "$OUT" || exit 2

find PBCatcher -name '*.lean' -type f > "$OUT/files.txt"
printf '%s\n' PBCatcher.lean PBCatcherKernel.lean >> "$OUT/files.txt"
printf '%s\n' "$FIXTURE" > "$OUT/fixture.txt"
printf '%s\n' run_meta run_cmd run_elab modifyEnv setEnv initialize \
  builtin_initialize '@[init' '[init' builtin_init ', init ' '@[export' \
  skipKernelTC addDeclWithoutChecking 'unsafe ' > "$OUT/patterns.txt"

status=0
fail() {
  echo "tripwire: FAIL: $*"
  status=1
}

# scan LIST PATTERN HITS: the lines of the files named in LIST that contain the
# fixed string PATTERN; grep errors go to $OUT/errors.txt.
scan() {
  xargs grep -H -n -F -e "$2" -- < "$1" > "$3" 2>> "$OUT/errors.txt"
}

: > "$OUT/errors.txt"
nfiles=$(wc -l < "$OUT/files.txt" | tr -d ' ')
scan "$OUT/files.txt" 'theorem' "$OUT/theorem_hits.txt"
ntheorem=$(wc -l < "$OUT/theorem_hits.txt" | tr -d ' ')
echo "tripwire: $nfiles project files, $ntheorem lines with 'theorem' (data control)"
if [ "$ntheorem" -eq 0 ]; then
  fail "the scan sees no project source"
fi

while IFS= read -r p; do
  scan "$OUT/files.txt" "$p" "$OUT/hits.txt"
  scan "$OUT/fixture.txt" "$p" "$OUT/fixture_hits.txt"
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
