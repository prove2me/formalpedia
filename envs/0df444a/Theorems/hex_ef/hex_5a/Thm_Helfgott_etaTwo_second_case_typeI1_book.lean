-- Prove2me | Theorems.hex_ef.hex_5a.Thm_Helfgott_etaTwo_second_case_typeI1_book
-- name    : Helfgott.etaTwo_second_case_typeI1_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T04:56:09.781432+00:00
-- url     : https://prove2.me/theorems/ef5aa8a6-f994-5046-84fa-c512a69b83c9
-- title:
--   Case (a)/(b), Type I, log part: |S_{I,log}| ≤ (0.0407 L²+14.1 L+15.7)T²
-- statement:
--   Helfgott Theorem 3.1.1, second case, half a: the logarithmic Type I sum. With z=T^3, q≤T²/349, U=⌊1225T⌋, one has |S_{I,log}(α,z,U)| ≤ (0.0407 L^2 + 14.1 L + 15.7) T^2, L=log T. This is typeI1_second (MinorArcs/SecondTypeI1.lean:315), the (a)/(b)-branch of [H, Lemma 4.2.3/4.2.1] where q' is large or δ' large; from TypeILogProof.lean + TypeIProof.lean.
-- source:
--   Helfgott, The Ternary Goldbach Conjecture, MinorArcs/SecondTypeI1.lean (typeI1_second)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums

open Real
open Helfgott

namespace Helfgott

theorem etaTwo_second_case_typeI1_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeILog α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)‖ ≤
      (0.0407 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 14.1 * Real.log (z ^ (1 / 3 : ℝ)) + 15.7) *
        (z ^ (1 / 3 : ℝ)) ^ 2 := by sorry

end Helfgott
