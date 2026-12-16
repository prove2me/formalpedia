-- Prove2me | Theorems.hex_df.hex_19.Thm_Chemotaxis_HigherDim_le_initial_add_linear
-- name    : Chemotaxis.HigherDim.le_initial_add_linear
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:59.829085+00:00
-- url     : https://prove2.me/theorems/df19e3a7-d779-52d5-a02b-8373aecaaddb
-- title:
--   Conditional linear upper bound above the initial density
-- statement:
--   Let $n$ be the ambient dimension and let $\Omega\subset\mathbb R^n$ be bounded, connected, and open with smooth boundary. Let $\phi$ be a global smooth defining function with $\Omega=\{x\mid\phi(x)<0\}$ and $\nabla\phi\ne0$ on $\{x\mid\phi(x)=0\}$. Let $\chi\ge0$ be the chemotactic sensitivity, $0<m<1$ the flux exponent, $a,b\ge0$ the logistic growth and damping rates, and $\alpha\in\mathbb R$ the damping exponent. Let $A,B,K\ge0$ be gradient, Laplacian, and coefficient bounds, respectively. Take an initial offset $0<\varepsilon\le1$, a density threshold $M$, a comparison slope $L$, and a time endpoint $T$, all real, with
--   $$
--   B+\chi K(mA+M^m)+aM<L,\qquad LT\le1.
--   $$
--   Let $g\in C^2(\mathbb R^n)$ be a nonnegative initial profile with $\|\nabla g(x)\|\le A g(x)^{1-m}$ for every $x\in\mathbb R^n$, $\Delta g(x)\le B$ for every $x\in\Omega$, and $g(x)+3\le M$ for every $x\in\overline\Omega$. Require the full gradient $\nabla g$ to vanish on $\partial\Omega$.
--
--   Let $u$ and $D$ be real-valued fields and $G$ an $\mathbb R^n$-valued field, all defined on $\mathbb R\times\mathbb R^n$. Assume that $u$ is jointly continuous and positive on $[0,T)\times\overline\Omega$ and that $u(0,x)=g(x)+\varepsilon$ for every $x\in\overline\Omega$. For each $t\in(0,T)$, assume that $u(t,\cdot)$ is $C^2$ on $\overline\Omega$, that $u$ is time differentiable at $(t,x)$ for every $x\in\Omega$, and that $\nabla u(t,x)\cdot\nabla\phi(x)=0$ for every $x\in\partial\Omega$, with the derivative taken within $\overline\Omega$.
--
--   The coefficient and equation hypotheses are conditional. At every $t\in(0,T)$ for which $u(t,y)\le M$ for all $y\in\overline\Omega$, require $\|G(t,x)\|\le K$ and $|D(t,x)|\le K$ for every $x\in\Omega$, and require the equation
--   $$
--   \partial_t u=\Delta u-\chi\bigl(mu^{m-1}G\cdot\nabla u+Du^m\bigr)+u(a-bu^\alpha)
--   $$
--   at every such interior point. Here $G$ and $D$ are the vector and scalar coefficients of the chemotactic term, $\nabla$ and $\Delta$ are the spatial gradient and Laplacian, and the dot and norm are Euclidean. Under these hypotheses,
--   $$
--   u(t,x)\le g(x)+\varepsilon+Lt\qquad\text{for every }t\in[0,T)\text{ and every }x\in\overline\Omega.
--   $$
--
--   This comparison bounds the density above by its initial profile plus a linear time increment. The coefficient bounds and the equation are required only at times when the entire spatial density is at most $M$.
-- source:
--   Chemotaxis/HigherDim/UpperBound.lean, lines 307-437, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_45.Def_Chemotaxis_HigherDim_SmoothDomain
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.HigherDim
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff

theorem Chemotaxis.HigherDim.le_initial_add_linear {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {χ m a b α A B K L M T ε : ℝ} (hχ : 0 ≤ χ) (hm : 0 < m) (hm1 : m < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : B + χ * K * (m * A + M ^ m) + a * M < L) (hLT : L * T ≤ 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hgA : ∀ x, ‖fderiv ℝ g x‖ ≤ A * g x ^ (1 - m)) (hgB : ∀ x ∈ Ω, Δ g x ≤ B)
    (hgM : ∀ x ∈ closure Ω, g x + 3 ≤ M) (hgn : ∀ x ∈ frontier Ω, fderiv ℝ g x = 0)
    {u D : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (huc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Ico 0 T ×ˢ closure Ω))
    (hinit : ∀ x ∈ closure Ω, u 0 x = g x + ε)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 < u t x)
    (hus : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (u t) (closure Ω))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => u s x) t)
    (hun : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hGD : ∀ t ∈ Ioo 0 T, (∀ y ∈ closure Ω, u t y ≤ M) →
      ∀ x ∈ Ω, ‖G t x‖ ≤ K ∧ |D t x| ≤ K)
    (heq : ∀ t ∈ Ioo 0 T, (∀ y ∈ closure Ω, u t y ≤ M) → ∀ x ∈ Ω,
      deriv (fun s => u s x) t = Δ (u t) x
        - χ * (m * u t x ^ (m - 1) * inner ℝ (G t x) (gradient (u t) x) +
          D t x * u t x ^ m) + u t x * (a - b * u t x ^ α)) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ g x + ε + L * t := by sorry
