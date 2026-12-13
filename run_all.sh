#!/usr/bin/env bash
# YM-290: run all verification layers locally.  Prints RUN_ALL_PASS on success.
set -euo pipefail
cd "$(dirname "$0")"
PY=${PY:-python3}
FORBID_LEAN='\bsorry\b|\badmit\b|native_decide|^import|^axiom'
FORBID_AX='sorryAx|Classical\.choice|ofReduceBool|ofReduceNat|trustCompiler'

echo "== (a) zero-float exact/Arb verification"
$PY -u verify/verify_zero_float.py | tee /tmp/ym290_a.log
grep -q "^ALL_PASS" /tmp/ym290_a.log
grep -q "^AST (0, 0, 0)" /tmp/ym290_a.log

echo "== (b) 50-digit mpmath cross-check"
$PY -u verify/hp_check.py | tee /tmp/ym290_b.log
grep -q "^HP_ALL_PASS" /tmp/ym290_b.log

echo "== (c) pytest -W error"
$PY -m pytest -W error -q tests

echo "== (d) Lean 4.36.0, Init only"
if grep -nE "$FORBID_LEAN" lean/YM290.lean; then echo "forbidden token in Lean source"; exit 1; fi
( cd lean && (cat YM290.lean; cat axioms_check.lean.in) > Audit.lean && lean -DwarningAsError=true Audit.lean > /tmp/ym290_d.log )
cat /tmp/ym290_d.log
if grep -qE "$FORBID_AX" /tmp/ym290_d.log; then echo "forbidden axiom"; exit 1; fi
NTH=$(grep -c '^#print axioms' lean/axioms_check.lean.in)
NOUT=$(grep -cE "does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound|propext, Quot\.sound)\]" /tmp/ym290_d.log || true)
NFREE=$(grep -c "does not depend on any axioms" /tmp/ym290_d.log || true)
test "$NTH" -eq "$NOUT"
echo "Lean OK: $NTH theorems, axioms within {propext, Quot.sound} ($NFREE of them axiom free)"

echo "== (e) paper"
( cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex > /dev/null )
if grep -E "Warning|pdfTeX warning|Overfull|Underfull" paper/main.log; then echo "LaTeX warnings"; exit 1; fi
if grep -nP "\x{2014}|\x{2013}" paper/main.tex; then echo "unicode dash"; exit 1; fi
if grep -n -- "--" paper/main.tex; then echo "double hyphen"; exit 1; fi
echo "RUN_ALL_PASS"
