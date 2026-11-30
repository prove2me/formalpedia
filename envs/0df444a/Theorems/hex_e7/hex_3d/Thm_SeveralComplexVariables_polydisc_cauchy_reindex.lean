-- Prove2me | Theorems.hex_e7.hex_3d.Thm_SeveralComplexVariables_polydisc_cauchy_reindex
-- name    : SeveralComplexVariables.polydisc_cauchy_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:18:18.777397+00:00
-- url     : https://prove2.me/theorems/e73dff27-d1c0-49ca-b916-39f2dae43687
-- title:
--   Several Complex Variables: polydisc cauchy reindex
-- statement:
--   Cauchy's polydisc formula for an arbitrary finite index type, integrated using any
--   enumeration by `Fin n`. No nonemptiness or positive-dimension hypothesis is needed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Reindex.lean#L56-L78
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Reindex.lean#L56-L78

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_97.hex_8a.Def_SeveralComplexVariables_Reindex
set_option autoImplicit true
@[expose] public section
public section
open Complex Function MeasureTheory Set
open scoped Classical Real
open SeveralComplexVariables
variable {ι κ F : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [Fintype ι]

theorem SeveralComplexVariables.polydisc_cauchy_reindex {n : ℕ} (e : Fin n ≃ ι)
    {f : (ι → ℂ) → F} {c w : ι → ℂ} {R : ι → ℝ}
    (hR : ∀ i, 0 < R i) (hw : ∀ i, ‖w i - c i‖ < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i)) :
    ((2 * π * I : ℂ) ^ n)⁻¹ • torusIntegral
      (fun z => (∏ i, (z i - w (e i))⁻¹) • f (z ∘ e.symm)) (c ∘ e) (R ∘ e) = f w := by sorry
