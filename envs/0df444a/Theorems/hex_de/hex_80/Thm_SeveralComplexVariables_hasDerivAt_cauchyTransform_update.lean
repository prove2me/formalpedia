-- Prove2me | Theorems.hex_de.hex_80.Thm_SeveralComplexVariables_hasDerivAt_cauchyTransform_update
-- name    : SeveralComplexVariables.hasDerivAt_cauchyTransform_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:17.883718+00:00
-- url     : https://prove2.me/theorems/de801eb2-c748-5c30-a4b9-fd07f3fefaba
-- title:
--   Several Complex Variables: has Deriv At cauchy Transform update
-- statement:
--   Coordinate differentiation under the fixed-contour higher Cauchy integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L145-L203
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L145-L203

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
omit [CompleteSpace E]

theorem SeveralComplexVariables.hasDerivAt_cauchyTransform_update {f : (Fin d → ℂ) → E}
    {c w : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hw : w ∈ polydiscWithRadii c R) (m : Fin d → ℕ) (i : Fin d) :
    HasDerivAt (fun a => cauchyTransform f c R m (update w i a))
      ((m i + 1 : ℂ) • cauchyTransform f c R (update m i (m i + 1)) w) (w i) := by sorry
