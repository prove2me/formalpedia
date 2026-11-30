-- Prove2me | Theorems.hex_f0.hex_61.Thm_Auto_sum_tail_endpointWeight
-- name    : Auto.sum_tail_endpointWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:38:22.924131+00:00
-- url     : https://prove2.me/theorems/f06112e2-2604-5a78-8af5-4b6bac57b4f8
-- title:
--   Auto: sum tail endpoint Weight
-- statement:
--   The Auto construction uses the sum tail endpoint Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1606-L1616
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1606-L1616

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

theorem Auto.sum_tail_endpointWeight (m : ℕ) (I : Finset (Fin (m + 2))) :
    ∑ i ∈ tailOf (m + 1) I, endpointWeight (m + 1) i =
      ∑ i ∈ I.erase 0, endpointWeight (m + 2) i := by sorry
