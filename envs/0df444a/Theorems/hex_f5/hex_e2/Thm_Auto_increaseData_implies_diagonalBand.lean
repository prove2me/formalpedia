-- Prove2me | Theorems.hex_f5.hex_e2.Thm_Auto_increaseData_implies_diagonalBand
-- name    : Auto.increaseData_implies_diagonalBand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:13.217486+00:00
-- url     : https://prove2.me/theorems/f5e2d078-3a26-5d3b-9727-e3c3f9cbdeee
-- title:
--   Auto: increase Data implies diagonal Band
-- statement:
--   **Proposition.**
--
--   Let $k\in\mathbb{N}$ with $1\le k\le n-1$ and $C\in[1,\infty)$. Suppose that
--   $\mathrm{IncreaseData}(k,C)$ holds. Then:
--
--   (i) If $k<n-1$, then
--
--   $$
--   \mathrm{DiagonalBand}(k,2^{15}C_{\text{Gaussian domination, combined},2}^{1/2}C^{1/2})
--   $$
--
--   holds.
--
--   (ii) If $k=n-1$, then $\mathrm{DiagonalBand}(n-1,2^{10}C)$ holds.
--
--   `Auto.gaussianDominationCombined` supplies the displayed
--   constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5053-L5058
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5053-L5058

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.increaseData_implies_diagonalBand {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) :
    IncreaseData n k C hk hkn hC →
      DiagonalBand n k (C_increaseDataImpliesDiagonalBand k n C) hk hkn
        (aux_one_le_C_increaseDataImpliesDiagonalBand k n hC) := by sorry
