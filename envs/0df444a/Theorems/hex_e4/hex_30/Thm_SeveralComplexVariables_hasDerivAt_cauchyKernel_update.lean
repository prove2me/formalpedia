-- Prove2me | Theorems.hex_e4.hex_30.Thm_SeveralComplexVariables_hasDerivAt_cauchyKernel_update
-- name    : SeveralComplexVariables.hasDerivAt_cauchyKernel_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:21.330886+00:00
-- url     : https://prove2.me/theorems/e430ef2f-114b-484a-b196-3dff674236c3
-- title:
--   Several Complex Variables: has Deriv At cauchy Kernel update
-- statement:
--   Differentiating in coordinate `i` raises that kernel exponent by one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L77-L91
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L77-L91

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

theorem SeveralComplexVariables.hasDerivAt_cauchyKernel_update (m : Fin d → ℕ) (w z : Fin d → ℂ)
    (i : Fin d) (v : ℂ) (hz : z i - v ≠ 0) :
    HasDerivAt (fun a => cauchyKernel m (update w i a) z)
      ((m i + 1 : ℂ) * cauchyKernel (update m i (m i + 1)) (update w i v) z) v := by sorry
