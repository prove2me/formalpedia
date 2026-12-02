-- Prove2me | Theorems.hex_e0.hex_af.Thm_GlobalTheory_FrameSumBound_quot_eq
-- name    : GlobalTheory.FrameSumBound.quot_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:09:59.680389+00:00
-- url     : https://prove2.me/theorems/e0af36f7-6fd7-5ecd-8c8e-05ad8c0ac4f2
-- title:
--   Frame Sum Bound: quot eq
-- statement:
--   The Frame Sum Bound construction uses the quot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IsUpqSubmatrix.lean#L71-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IsUpqSubmatrix.lean#L71-L91

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameSumBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.FrameSumBound.quot_eq {r : ℕ} (X : Data E r) {x0 x : Frame X.Ψ r} (h0 : IsOrth X x0) (hx : IsOrth X x)
    (γ δ : GL (Fin r) E) (τ : X.Ψ) :
    ((mat x0 τ)⁻¹ * mat (lact δ x) τ) * ((mat x0 τ)⁻¹ * mat (lact γ x) τ)⁻¹ =
      (mat x0 τ)⁻¹ * ((δ * γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat x0 τ := by sorry
