-- Prove2me | Theorems.hex_e6.hex_bc.Thm_ssc_d1_hermite_integer_recovery
-- name    : ssc_d1_hermite_integer_recovery
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:34.967182+00:00
-- url     : https://prove2.me/theorems/e6bcafc6-d02b-508d-b465-e97f18fa0f4d
-- title:
--   Hermite recovery from a single integer subtotal
-- statement:
--   The Hermite output at the centered grid point equals the rational residue of the integer subtotal over all active terms divided by the fixed denominator.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, exact Hermite recombination. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery

open Ssc Ssc.D1 Ssc.D1.RationalJet

theorem ssc_d1_hermite_integer_recovery {a : ℕ} (b : Grid a) (u M p : ℕ) (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t)) :
    let A := activeTerms (a:=a) u ((3*M+u-1)/u)
    let D := sharedDen a u M
    recover u M p (centeredGridRep b) data=rationalResidue p ((subtotal b u M p data A:ℚ)/D) := by sorry
