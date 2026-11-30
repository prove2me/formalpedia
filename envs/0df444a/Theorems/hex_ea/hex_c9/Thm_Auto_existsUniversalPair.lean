-- Prove2me | Theorems.hex_ea.hex_c9.Thm_Auto_existsUniversalPair
-- name    : Auto.existsUniversalPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:44:59.241562+00:00
-- url     : https://prove2.me/theorems/eac98d40-877d-5bb7-af67-2510b6d1fe38
-- title:
--   Auto: exists Universal Pair
-- statement:
--   **Lemma (Existence of a universal pair).**
--
--   There exists a universal pair.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L1000-L1011
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L1000-L1011

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.existsUniversalPair : ∃ φ₀ φ₁ : SchwartzMap ℝ ℝ, uniPair φ₀ φ₁ := by sorry
