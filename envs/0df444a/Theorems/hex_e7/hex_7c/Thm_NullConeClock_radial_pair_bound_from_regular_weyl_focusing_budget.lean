-- Prove2me | Theorems.hex_e7.hex_7c.Thm_NullConeClock_radial_pair_bound_from_regular_weyl_focusing_budget
-- name    : NullConeClock.radial_pair_bound_from_regular_weyl_focusing_budget
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T07:19:52.010753+00:00
-- url     : https://prove2.me/theorems/e77cfdcb-bfab-56eb-8046-ecccca721b72
-- title:
--   A radial pair log bound from a quadratic Weyl focusing comparison
-- statement:
--   Assume the regular radial Weyl data, commutator, orthogonality, and cut form in the published focusing theorem. Let $s_N$ be eventually positive and suppose the same cut form $Q_N$ satisfies $Q_N\leq D s_N$ eventually for a constant $D>0$. Then some constant $A>0$ gives $N^2\leq A s_N$ eventually, and on the same tail the radial pair sine sum through $N$ is at most $1+(\log A+\log s_N)/2$.
-- source:
--   Joint application of Weyl focusing lower bound by scuba8684 (https://prove2.me/theorems/34117c42-cd87-5896-881f-47623e2a4bec) and radial pair log bound by Xeroth (https://prove2.me/theorems/481c8dc8-49a4-5bd2-a506-60310c8c3619).

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open Real intervalIntegral Finset Filter
open scoped Topology

theorem NullConeClock.radial_pair_bound_from_regular_weyl_focusing_budget {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε L ℏ κ : ℝ)
    (hε : 0 < ε) (hL : ε < L) (hℏ : 0 < ℏ) (hκ : 0 < κ) (ψ : H) (hψ : ψ ≠ 0)
    (x y : (N : ℕ) → Fin N → E) (T : E → H) (Tsub : ∀ u v, T (u-v) = T u-T v)
    (Tsmul : ∀ (r : ℝ) u, T (r • u) = (r : ℂ) • T u) (Q : ℕ → ℝ)
    (s : ℕ → ℝ) (D : ℝ) (hD : 0 < D)
    (hScale : ∀ᶠ N in atTop, 0 < s N)
    (hbudget : ∀ᶠ N in atTop, Q N ≤ D * s N) :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    let l := fun N : ℕ => (L-ε)/(N:ℝ)
    let o := fun N (i : ℕ) => ε+(i:ℝ)*l N
    let τ := fun N i z => (z-o N i)/l N
    let gram := fun N i (p q : ℝ → ℝ) => ∫ z in o N i..(o N i+l N), z^3*(p (τ N i z)*q (τ N i z))
    let f := fun N i z => z*u (τ N i z)
    let g := fun N i z => z*v (τ N i z)
    let br := fun N i => (1/(2*κ)) * ∫ z in o N i..(o N i+l N),
      deriv (f N i) z*g N i z + u (τ N i z)*(∫ j in o N i..z, v (τ N i j))
    (∀ (N : ℕ) (i : Fin N), ‖x N i‖^2 = gram N i u u ∧ inner ℝ (x N i) (y N i) = gram N i u v ∧
        ‖y N i‖^2 = gram N i v v ∧ 2*(inner ℂ (T (x N i)) (T (y N i))).im = ℏ*br N i*‖ψ‖^2) →
    (∀ (N : ℕ) (i j : Fin N), i ≠ j → inner ℝ (x N i) (x N j) = 0 ∧ inner ℝ (x N i) (y N j) = 0 ∧
        inner ℝ (y N i) (x N j) = 0 ∧ inner ℝ (y N i) (y N j) = 0) →
    (∀ (N : ℕ) (z : Fin N × Bool → E), Orthonormal ℝ z →
        (∑ i : Fin N, (‖T (z (i,false))‖^2 + ‖T (z (i,true))‖^2)/4) ≤ Q N) →
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^2 ≤ A * s N ∧
      (∑ k ∈ Finset.Icc 1 N, ((s N) / 2) * Real.sin (2 * (k : ℝ) / s N) / (k : ℝ)^2)
        ≤ 1 + (Real.log A + Real.log (s N)) / 2 := by sorry
