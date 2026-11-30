-- Prove2me | Theorems.hex_e5.hex_ed.Thm_GlobalTheory_span_range_X_eq_ker_constantCoeff
-- name    : GlobalTheory.span_range_X_eq_ker_constantCoeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:35.958064+00:00
-- url     : https://prove2.me/theorems/e5ed6e66-dce6-45e4-8d27-64f7c4a8887b
-- title:
--   Global Theory: span range X eq ker constant Coeff
-- statement:
--   The Global Theory construction uses the span range X eq ker constant Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeHeightSpanRangeXMvPolynomial.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeHeightSpanRangeXMvPolynomial.lean#L7-L28

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_ee.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeHeightSpanRangeXMvPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.span_range_X_eq_ker_constantCoeff (k : Type) [Field k] (n : ℕ) :
    Ideal.span (Set.range (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) k)))
      = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) k →+* k) := by sorry
