-- Prove2me | Theorems.hex_fd.hex_8f.Thm_Auto_selected_energy_le_doubled_energy
-- name    : Auto.selected_energy_le_doubled_energy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:02.74384+00:00
-- url     : https://prove2.me/theorems/fd8fefbb-082f-59a7-a214-cc7a5122ad9f
-- title:
--   Auto: selected energy le doubled energy
-- statement:
--   The Auto construction uses the selected energy le doubled energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L569-L607
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L569-L607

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

theorem Auto.selected_energy_le_doubled_energy {B : Type*} [SeminormedAddCommGroup B]
    {J k : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ) (e : Fin k → Fin J) (hk : 0 < k) :
    (∑ i, ‖a (N (e i).succ) - a (N (e i).castSucc)‖ ^ (2 : ℕ)) ≤
      ∑ q, ‖a (doubledEndpoint N e (allJumpEnd hk q)) -
        a (doubledEndpoint N e (allJumpStart hk q))‖ ^ (2 : ℕ) := by sorry
