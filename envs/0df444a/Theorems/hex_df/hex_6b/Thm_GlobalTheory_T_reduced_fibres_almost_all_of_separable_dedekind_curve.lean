-- Prove2me | Theorems.hex_df.hex_6b.Thm_GlobalTheory_T_reduced_fibres_almost_all_of_separable_dedekind_curve
-- name    : GlobalTheory.T.reduced_fibres_almost_all_of_separable_dedekind_curve
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:47.760876+00:00
-- url     : https://prove2.me/theorems/df6b2c59-35a8-5398-a921-3183261c44bc
-- title:
--   T: reduced fibres almost all of separable dedekind curve
-- statement:
--   The T construction uses the reduced fibres almost all of separable dedekind curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedFibresAlmostAllOfSeparableDedekindCurveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedFibresAlmostAllOfSeparableDedekindCurveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFibresAlmostAllOfSeparableDedekindCurve
import Mathlib
import Definitions.hex_cb.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFibresAlmostAllOfSeparableDedekindCurveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reduced_fibres_almost_all_of_separable_dedekind_curve : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A] (y : A), (Polynomial.aeval (R := k) y).Finite → Function.Injective (Polynomial.aeval (R := k) y) → Algebra.IsSeparable (IntermediateField.adjoin k {algebraMap A (FractionRing A) y}) (FractionRing A) → ∃ δ : k[X], δ ≠ 0 ∧ ∀ α : k, δ.eval α ≠ 0 → ∀ Q : Ideal A, Q.IsMaximal → y - algebraMap k A α ∉ Q ^ 2 := by sorry
