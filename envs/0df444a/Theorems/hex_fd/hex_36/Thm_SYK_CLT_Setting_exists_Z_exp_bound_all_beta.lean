-- Prove2me | Theorems.hex_fd.hex_36.Thm_SYK_CLT_Setting_exists_Z_exp_bound_all_beta
-- name    : SYK.CLT.Setting.exists_Z_exp_bound_all_beta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:48.518508+00:00
-- url     : https://prove2.me/theorems/fd3640a9-ff38-5a18-aac3-0c4094a5aee3
-- title:
--   Setting: exists Z exp bound all beta
-- statement:
--   There is C ≥ 0 such that Z_β(g) ≤ exp(C |β| ‖g‖) for every β and g.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L172-L178
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L172-L178

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.exists_Z_exp_bound_all_beta {q : ℕ} (S : Setting q) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (g : CouplingSpace (S.N n) q),
      S.Z β n g ≤ Real.exp (C * |β| * ‖g‖) := by sorry
