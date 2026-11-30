-- Prove2me | Theorems.hex_e1.hex_54.Thm_Auto_chain_variation_rpow_bound
-- name    : Auto.chain_variation_rpow_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:11.931883+00:00
-- url     : https://prove2.me/theorems/e15441a9-d099-4c5c-817d-301c0d9795b6
-- title:
--   Auto: chain variation rpow bound
-- statement:
--   The Auto construction uses the chain variation rpow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L927-L952
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L927-L952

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

theorem Auto.chain_variation_rpow_bound {B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    {r0 D r : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D) (hr : r0 < r)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0)) :
    (∑ j : Fin J, ‖a (N j.succ) - a (N j.castSucc)‖ ^ r) ≤
      (2 ^ (1 - 1 / r0) * √D) ^ r * (r / (r - r0)) := by sorry
