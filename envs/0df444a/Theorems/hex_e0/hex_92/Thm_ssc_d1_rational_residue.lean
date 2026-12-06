-- Prove2me | Theorems.hex_e0.hex_92.Thm_ssc_d1_rational_residue
-- name    : ssc_d1_rational_residue
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:20.500255+00:00
-- url     : https://prove2.me/theorems/e092100c-c6af-5eb7-8ea6-20428b12638c
-- title:
--   Exact modular interpretation of two-adic accuracy for rational coordinates
-- statement:
--   Reducing a rational of two-adic norm at most one is multiplication of the numerator by the modular inverse of the denominator. Equality modulo two to the p is equivalent to a two-adic error at most two to the minus p.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), App. D.4.1 and Lemma D.5, coordinate reduction. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_92.hex_ea.Def_SscResidues

theorem ssc_d1_rational_residue (p : ℕ) (x y : Ssc.D1.dyadicIntegers) :
    Ssc.D1.rationalResidue p x = Ssc.D1.residueHom p x ∧
      (Ssc.D1.residueHom p x=Ssc.D1.residueHom p y ↔
        padicNorm 2 ((x:ℚ)-y) ≤ 1/(2:ℚ)^p) := by sorry
