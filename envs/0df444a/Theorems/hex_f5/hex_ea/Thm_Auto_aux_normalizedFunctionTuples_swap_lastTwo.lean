-- Prove2me | Theorems.hex_f5.hex_ea.Thm_Auto_aux_normalizedFunctionTuples_swap_lastTwo
-- name    : Auto.aux_normalizedFunctionTuples_swap_lastTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:11:43.756661+00:00
-- url     : https://prove2.me/theorems/f5eaf29c-e1e7-5a23-8973-eb3b064e96e8
-- title:
--   Auto: aux normalized Function Tuples swap last Two
-- statement:
--   Auxiliary preservation of normalized function tuples under the interchange of
--   the final two functions.  It is used by
--   `doublyCancellativeCauchySchwarz_bound`, where those two functions have the
--   same prescribed exponent.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2213-L2242
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2213-L2242

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_normalizedFunctionTuples_swap_lastTwo (n : ℕ) (hn : 2 ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    (fun i => F (Equiv.swap (⟨n - 2, by omega⟩ : Fin n)
      (⟨n - 1, by omega⟩ : Fin n) i)) ∈
      normalizedFunctionTuples n := by sorry
