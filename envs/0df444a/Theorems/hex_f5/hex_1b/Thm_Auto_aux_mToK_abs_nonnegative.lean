-- Prove2me | Theorems.hex_f5.hex_1b.Thm_Auto_aux_mToK_abs_nonnegative
-- name    : Auto.aux_mToK_abs_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:34:12.836235+00:00
-- url     : https://prove2.me/theorems/f51bd161-d3bb-5194-9eca-280cbea14371
-- title:
--   Auto: aux m To K abs nonnegative
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It gives the pointwise nonnegativity of the M-to-K
--   image of an absolute kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2624-L2630
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2624-L2630

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToK_abs_nonnegative (k : ℕ) (hk : 1 ≤ k) (M : MKernel k)
    (z : RealVector k × ℝ) :
    0 ≤ mToK k hk (fun y => |M y|) z := by sorry
