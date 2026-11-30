-- Prove2me | Theorems.hex_df.hex_78.Thm_SeveralComplexVariables_norm_partialDeriv_le_of_slice
-- name    : SeveralComplexVariables.norm_partialDeriv_le_of_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:07.017396+00:00
-- url     : https://prove2.me/theorems/df787086-1212-459a-b413-91cc205f24f2
-- title:
--   Several Complex Variables: norm partial Deriv le of slice
-- statement:
--   Cauchy's first derivative bound only needs holomorphy along the chosen coordinate disc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyEstimates.lean#L38-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyEstimates.lean#L38-L44

module
public import Mathlib.Analysis.Complex.Liouville
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
set_option autoImplicit true
@[expose] public section
public section
open Complex Function Metric Set
open scoped Classical
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
omit [Fintype ι]

theorem SeveralComplexVariables.norm_partialDeriv_le_of_slice {f : (ι → ℂ) → F} {z : ι → ℂ}
    (i : ι) {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ (fun w => f (update z i w)) (closedBall (z i) r))
    (hM : ∀ w ∈ sphere (z i) r, ‖f (update z i w)‖ ≤ M) :
    ‖partialDeriv i f z‖ ≤ M / r := by sorry
