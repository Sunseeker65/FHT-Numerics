#!/usr/bin/env bash
# Writes the summary of a run. It only reads the logs and never decides whether a run is green.
# Outcomes of the steps come in as STEP_SETUP, STEP_CACHE, STEP_BUILD, STEP_AUDIT.
set -uo pipefail

failed=""
for pair in "Install Lean and fix the versions=${STEP_SETUP:-}" "leanprover/lean-action (Lean, Mathlib cache)=${STEP_CACHE:-}" \
            "Build=${STEP_BUILD:-}" "Audit axioms=${STEP_AUDIT:-}"; do
  outcome="${pair##*=}"
  if [ "$outcome" != success ] && [ -z "$failed" ]; then failed="${pair%=*} ($outcome)"; fi
done
audit=$(grep -hoE 'AUDIT PASS.*' audit.log 2>/dev/null | head -1)

if [ -z "$failed" ] && [ -n "$audit" ]; then
  echo "## GREEN: ${audit#AUDIT PASS: }"
else
  echo "## RED at: ${failed:-Audit axioms (no AUDIT PASS)}"
fi
echo
echo "- Commit: \`$(git log -1 --format='%h %s' 2>/dev/null)\` on \`${GITHUB_REF_NAME:-?}\`, attempt ${GITHUB_RUN_ATTEMPT:-?}"
echo "- Versions: \`$(cat lean-toolchain 2>/dev/null)\`, Mathlib \`$(jq -r '.packages[] | select(.name == "mathlib") | "\(.inputRev) \(.rev[0:10])"' lake-manifest.json 2>/dev/null)\`"
echo "- Definitions.lean: \`$(git hash-object FHTNumerics/Definitions.lean 2>/dev/null | cut -c1-10)\` (the same value means the same file)"
echo "- Build: ${BUILD_ERRORS:-?} errors, ${BUILD_WARNINGS:-?} warnings, ${BUILD_SECONDS:-?} s"
echo

if [ "${STEP_BUILD:-}" = failure ]; then
  echo "### Modules with errors (✖) or warnings (⚠)"
  echo '```'
  # A module that needs a failed one is not tried and does not appear here.
  grep -E '^(✖|⚠)' build.log || echo "None named."
  echo '```'
  echo "### Errors and warnings in full"
  echo '```'
  # From each error or warning up to the next target, so that the goals stay complete.
  found=$(awk '/^(✔|✖|⚠|ℹ|Some required|Build completed)/ {p=0} /^(error|warning):/ {p=1} p' build.log | head -c 200000)
  if [ -n "$found" ]; then printf '%s\n' "$found"; else tail -n 60 build.log; fi
  echo '```'
elif [ "${STEP_AUDIT:-}" = failure ]; then
  echo "### Output of the audit"
  echo '```'
  tail -n 60 audit.log 2>/dev/null || echo "No output."
  echo '```'
elif [ -n "$failed" ]; then
  echo "The run stopped before any proof was checked. This says nothing about the proofs."
  echo "The cause is in the log of the step named above. A download error such as 503 usually goes away with \"Re-run jobs\"."
fi

if [ "${STEP_AUDIT:-}" = success ]; then
  lake env lean Report.lean > report.log 2>&1
  proved=$(grep -c '^PROVED ' report.log)
  open=$(grep -c '^OPEN ' report.log)
  if [ $((proved + open)) -eq 0 ]; then
    echo "### The numbers r: list not available"
    echo '```'
    head -n 30 report.log
    echo '```'
  else
    echo "### The numbers r: $proved of $((proved + open)) proved nonzero"
    echo
    echo "| Proved | Theorem |"
    echo "| --- | --- |"
    sed -nE 's/^PROVED ([^ ]+) ([^ ]+)$/| `\1` | `\2` |/p' report.log
    echo
    [ "$open" -gt 0 ] || echo "Open: none"
    [ "$open" -eq 0 ] || echo "Open: $(sed -nE 's/^OPEN ([^ ]+)$/`\1`/p' report.log | paste -sd ' ' -)"
    echo
    echo "### Statements in Results.lean"
    echo '```'
    sed -nE 's/^RESULT //p' report.log
    echo '```'
    echo "Theorems per module: $(sed -nE 's/^AUDIT FHTNumerics\.([A-Za-z]+): ([0-9]+) theorems$/\1 \2/p' audit.log 2>/dev/null | paste -sd ',' - | sed 's/,/, /g')"
  fi
fi
