-- Prove2me | Theorems.hex_e0.hex_8e.Thm_Auto_increaseDataGaussianExpansion
-- name    : Auto.increaseDataGaussianExpansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:27.451138+00:00
-- url     : https://prove2.me/theorems/e08e0a7e-f98a-556d-9c54-466dabd0fb89
-- title:
--   Auto: increase Data Gaussian Expansion
-- statement:
--   **Proposition (Gaussian domination - reduction variant).**
--
--   Let the notation and conclusions of Proposition
--   `Auto.increaseDataBracketDomination` hold. For
--   $b\in\mathcal B_h$ and
--   $m=(m_0,m_1)\in\mathbb N^2$, define
--
--   $$
--   p_{h,b,m}
--   =
--   \left(
--   2^{m_0}\beta_{h,b}^0,
--   2^{m_1}\beta_{h,b}^1
--   \right)\in A^2.
--   $$
--
--   Then
--
--   $$
--       \Delta(p_{h,b,m})
--       \leq
--       2(1+h)
--       +
--       |m|,
--   $$
--
--   and
--
--   $$
--   |N_{h,j}(v)| \leq C_{\text{Gaussian domination - reduction variant}} 2^{-h/3} \sum_{b\in\mathcal
--       B_h} \sum_{m\in\mathbb N^2} 2^{-|m|/6} G_{p_{h,b,m}(j),u_{h,b}}(v).
--   $$
--
--   where $ C_{\text{Gaussian domination - reduction variant}}
--   =
--   2^3C_{\text{Gaussian domination}}^2C_{\text{bracket domination - reduction variant},1}.$
--   The   series on the right-hand side converges for every
--   $v\in\mathbb R^2$ and in $L^1(\mathbb R^2)$.
--
--   See also `Auto.increaseDataGaussianExpansion`,
--   `Auto.gaussianDomination`,
--   `Auto.increaseDataBracketDomination`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5677-L5701
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5677-L5701

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.increaseDataGaussianExpansion {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) :
    Nonempty (aux_ReductionGaussianExpansionWitness (n := n) D h) := by sorry
