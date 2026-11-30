-- Prove2me | Theorems.hex_ec.hex_19.Thm_SharpIntermediateSubgroupBounds_summable_nat_odd_gaussian_inv_pow
-- name    : SharpIntermediateSubgroupBounds.summable_nat_odd_gaussian_inv_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:47:58.514375+00:00
-- url     : https://prove2.me/theorems/ec19aa0b-911f-4def-baee-64508942d50f
-- title:
--   Sharp Intermediate Subgroup Bounds: summable nat odd gaussian inv pow
-- statement:
--   The Sharp Intermediate Subgroup Bounds construction uses the summable nat odd gaussian inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Gaussian.lean#L743-L755
-- source:
--   https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Gaussian.lean#L743-L755

import Definitions.hex_1d.hex_fe.Def_SharpIntermediateSubgroupBounds_QBinomial
import Definitions.hex_c8.hex_79.Def_SharpIntermediateSubgroupBounds_Theta
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.Tannery
import Definitions.hex_ae.hex_9a.Def_SharpIntermediateSubgroupBounds_Gaussian
set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open scoped BigOperators Topology
open Filter Finset Real

theorem SharpIntermediateSubgroupBounds.summable_nat_odd_gaussian_inv_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun j : ℕ ↦ (p : ℝ)⁻¹ ^ (j * (j + 1))) := by sorry
