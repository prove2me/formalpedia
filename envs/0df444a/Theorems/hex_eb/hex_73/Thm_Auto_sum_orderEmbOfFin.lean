-- Prove2me | Theorems.hex_eb.hex_73.Thm_Auto_sum_orderEmbOfFin
-- name    : Auto.sum_orderEmbOfFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:03.067051+00:00
-- url     : https://prove2.me/theorems/eb738548-57a2-559e-9276-6ec50c063f81
-- title:
--   Auto: sum order Emb Of Fin
-- statement:
--   The Auto construction uses the sum order Emb Of Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L609-L618
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L609-L618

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

theorem Auto.sum_orderEmbOfFin {J : ℕ} (s : Finset (Fin J)) (f : Fin J → ℝ) :
    (∑ i, f (s.orderEmbOfFin rfl i)) = ∑ j ∈ s, f j := by sorry
