-- Prove2me | Theorems.hex_eb.hex_51.Thm_Auto_aux_reduction_hzero_pointwise
-- name    : Auto.aux_reduction_hzero_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:10.209693+00:00
-- url     : https://prove2.me/theorems/eb51c682-dc40-5beb-bb73-54f8c0e794c8
-- title:
--   Auto: aux reduction hzero pointwise
-- statement:
--   Pointwise height-zero reduction to the finite integrable majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4515-L4597
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4515-L4597

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_hzero_pointwise {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (j : ℤ) (w0 w1 p : ℝ) :
    |rhoKernel n D.a 0 j (w0 + p) * D.kernel j (-w1 - p, w1 - p)| ≤
      C_rhoKernelsReduction * ∑ q ∈ D.triples,
        aux_reduction_hzero_integrand D q j w0 w1 p := by sorry
