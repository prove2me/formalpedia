-- Prove2me | Theorems.hex_fe.hex_c8.Thm_Auto_phiPosV2
-- name    : Auto.phiPosV2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:55.868162+00:00
-- url     : https://prove2.me/theorems/fec8844a-77a3-52fa-83b6-a7e8f92b8944
-- title:
--   Auto: phi Pos V2
-- statement:
--   **Lemma.**
--
--   Let
--   $\Psi:\mathbb{R}^2\to \mathbb{R}$ be such   that $\Psi(u_0,u_1)=\Psi(u_1,u_0)$ for all $(u_0,u_1)\in
--   \mathbb{R}^2$ and such that
--   for all bounded functions $g:\mathbb{R}\to\mathbb{R}$,
--
--   $$
--       \int_{\mathbb{R}^2} g(u_0){g(u_1)} \Psi(u)\,du \ge 0
--   $$
--
--   Then for all $\xi\in \mathbb{R}$,
--   $$
--   \widehat{\Psi}(\xi,-\xi)\geq 0.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2089-L2182
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2089-L2182

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.phiPosV2 (Psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2), Psi u = Psi (aux_swapTwo u))
    (hpos : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2), g (u 0) * g (u 1) * Psi u)
    (xi : ℝ) :
    0 ≤ (FourierTransform.fourier (fun u : EuclideanSpace ℝ (Fin 2) ↦ (Psi u : ℂ))
      (WithLp.toLp 2 ![xi, -xi])).re := by sorry
