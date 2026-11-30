-- Prove2me | Theorems.hex_fa.hex_bd.Thm_Auto_integralFct
-- name    : Auto.integralFct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:12:36.467176+00:00
-- url     : https://prove2.me/theorems/fabd8399-dd55-5421-b409-3d734d4b870d
-- title:
--   Auto: integral Fct
-- statement:
--   **Lemma.**
--
--   Let $\psi:\mathbb{R}\to \mathbb{R}$ be a Schwartz function and assume that
--
--   $$
--                 \textup{supp}(\widehat{\psi})
--   \subset  [-1,-2^{-2}]\cup [2^{-2},1]
--   $$
--
--   Let $\Psi:\mathbb{R}^2\to \mathbb{R}$ be defined as
--
--   $$
--   \Psi(u,v) = \int_1^2 \psi_{(t)}(u) \psi_{(t)}(v) \tfrac{dt}{t}
--   $$
--
--   and let $\ell\in\mathbb{Z}$.
--      Then
--
--   1. For all $(u,v)\in \mathbb{R}^2$,  $\Psi_{(2^\ell)}(u,v) = \Psi_{(2^\ell)}(v,u)$
--
--   1. For all bounded functions $f:\mathbb{R}\to\mathbb{R}$,
--
--      $$
--      \int_{\mathbb{R}^2} f(u){f(v)} \Psi_{(2^\ell)}(u,v)\,dudv
--      \ge 0
--      $$
--
--   1. $         \textup{supp}(\widehat{\Psi_{(2^\ell)}})
--   \subset  ([-2^{-\ell},-2^{-3-\ell}]\cup [2^{-3-\ell},2^{-\ell}])^2 \subset
--      \textup{Ann}_1(2^{-\ell},2^3)^2$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2017-L2070
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2017-L2070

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

theorem Auto.integralFct (psi : SchwartzMap ℝ ℝ)
    (hpsi : Function.support
      (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
        Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (ell : ℤ) :
    (∀ u : EuclideanSpace ℝ (Fin 2),
      aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x) u =
        aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x)
          (aux_swapTwo u)) ∧
    (∀ f : ℝ → ℝ, aux_bounded f →
      0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2),
        f (u 0) * f (u 1) *
          aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x) u) ∧
    (Function.support (FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x) u : ℂ))) ⊆
        aux_productSet (aux_integralFctBand ell) ∧
      aux_productSet (aux_integralFctBand ell) ⊆
        aux_productSet (aux_annulusOne ((2 : ℝ) ^ (-ell)) ((2 : ℝ) ^ 3))) := by sorry
