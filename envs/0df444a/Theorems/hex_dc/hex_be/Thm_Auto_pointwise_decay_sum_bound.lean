-- Prove2me | Theorems.hex_dc.hex_be.Thm_Auto_pointwise_decay_sum_bound
-- name    : Auto.pointwise_decay_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:43.249171+00:00
-- url     : https://prove2.me/theorems/dcbe9df9-246b-5e93-813f-ce2b5bcbf008
-- title:
--   Auto: pointwise decay sum bound
-- statement:
--   The Auto construction uses the pointwise decay sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L444-L490
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L444-L490

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.pointwise_decay_sum_bound {J : ℕ} {d : Fin J → ℝ}
    {C r r0 : ℝ} (hC : 0 ≤ C) (hr0 : 0 < r0) (hr : r0 < r)
    (hd : ∀ i, 0 ≤ d i)
    (hpoint : ∀ i, d i ≤ C * ((i.val + 1 : ℕ) : ℝ) ^ (-1 / r0)) :
    (∑ i, (d i) ^ r) ≤ C ^ r * (r / (r - r0)) := by sorry
