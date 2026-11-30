-- Prove2me | Theorems.hex_e7.hex_43.Thm_GlobalTheory_T_real_complex_span_orthonormal_skew_family
-- name    : GlobalTheory.T.real_complex_span_orthonormal_skew_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:48:52.439348+00:00
-- url     : https://prove2.me/theorems/e7434afe-d535-571a-8b30-e297ecffc4ee
-- title:
--   T: real complex span orthonormal skew family
-- statement:
--   The T construction uses the real complex span orthonormal skew family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealComplexSpanOrthonormalSkewFamilyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealComplexSpanOrthonormalSkewFamilyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealComplexSpanOrthonormalSkewFamily
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_c1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealComplexSpanOrthonormalSkewFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.real_complex_span_orthonormal_skew_family : ∀ (n d : ℕ) (ε : Fin n → Bool) (B : Fin d → Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin d)), (∀ i k, (B i * (B k)ᴴ).trace = if i = k then 1 else 0) → (∀ i, Formalism.REAL.inG ε (B i)) → (∀ X, (X ∈ Submodule.span ℂ (B '' s) ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (B '' s)) ∧ (∀ X ∈ Submodule.span ℂ (B '' s), ∀ i, i ∉ s → (X * (B i)ᴴ).trace = 0) ∧ ∀ X i, (Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε * (B i)ᴴ).trace = - starRingEnd ℂ (X * (B i)ᴴ).trace := by sorry
