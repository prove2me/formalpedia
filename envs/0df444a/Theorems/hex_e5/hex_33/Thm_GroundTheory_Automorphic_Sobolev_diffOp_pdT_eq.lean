-- Prove2me | Theorems.hex_e5.hex_33.Thm_GroundTheory_Automorphic_Sobolev_diffOp_pdT_eq
-- name    : GroundTheory.Automorphic.Sobolev.diffOp_pdT_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:12.391803+00:00
-- url     : https://prove2.me/theorems/e53393b3-527e-4d07-9b7c-2e1efd968dc7
-- title:
--   Sobolev: diff Op pd T eq
-- statement:
--   The Sobolev construction uses the diff Op pd T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L193-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L193-L212

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.diffOp_pdT_eq {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α)) {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {k : ℕ} (I : Fin k → Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    diffOp A a (pdT I u) x = ∑ α ∈ A, (a α x * pdT I (pderiv α u) x -
      pdT I (fun y ↦ a α y * pderiv α u y) x) := by sorry
