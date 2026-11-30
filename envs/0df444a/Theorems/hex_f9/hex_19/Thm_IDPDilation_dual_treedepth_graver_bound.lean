-- Prove2me | Theorems.hex_f9.hex_19.Thm_IDPDilation_dual_treedepth_graver_bound
-- name    : IDPDilation.dual_treedepth_graver_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:24.562715+00:00
-- url     : https://prove2.me/theorems/f9199f9b-30f2-482a-ad38-0eae6550287c
-- title:
--   Graver elements of matrices of bounded dual treedepth have $\ell_1$-norm at most $(2\Delta+1)^{2^{d}-1}$ (Knop–Pilipczuk–Wrochna bound, used in Ligthart's Corollary 13)
-- statement:
--   Let $A\in\mathbb Z^{\rho\times\tau}$ have entries bounded by $\Delta$ in absolute value, and let $S$ be a set of rows such that the dual graph of $A$ restricted to $S$ has treedepth at most $d$. Then every integral vector $y$ with $(Ay)_i=0$ for all $i\in S$ is a sum
--
--   $$y=g_1+\dots+g_k$$
--
--   of integral vectors $g_l$ that also satisfy $(Ag_l)_i=0$ for $i\in S$, are conformal to $y$ ($g_{l,j}y_j\ge0$ and $|g_{l,j}|\le|y_j|$ for every coordinate $j$), and have small $\ell_1$-norm:
--
--   $$\|g_l\|_1\le(2\Delta+1)^{2^d-1}.$$
--
--   In particular the $\ell_1$-Graver complexity of a matrix of dual treedepth $d$ and coefficients bounded by $\Delta$ is at most $(2\Delta+1)^{2^d-1}$. This is the bound of Knop, Pilipczuk and Wrochna, which Ligthart uses in the proof of Corollary 13 to apply Lemma 9 with $U=O(\Delta)^{2^d}$.
--
--   **Formalization Note** Dual treedepth is the published definition `IDPDilation.DualTDLe` (recursive characterization of treedepth of the dual graph, on a row set $S$). The Graver decomposition is stated as a list of conformal kernel vectors summing to $y$; restricting to a row set $S$ means only the rows in $S$ are imposed.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, proof of Corollary 13 (p. 13): 'the ℓ1-Graver complexity bound by Knop, Pilipczuk, and Wrochna [33] shows that we can apply Lemma 9 for U = O(Δ)^{2^d}'; [33] D. Knop, M. Pilipczuk, M. Wrochna, Tight complexity lower bounds for integer linear programming with few constraints, ACM ToCT 12(3), 2020, Lemma 25 (g_1(A) ≤ (2‖A‖_∞+1)^{2^{td_D(A)}−1}).

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

open Matrix

namespace IDPDilation

theorem dual_treedepth_graver_bound {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (d : ℕ) (S : Finset ρ)
    (hS : DualTDLe A d S) (y : τ → ℤ) (hy : ∀ i ∈ S, (A *ᵥ y) i = 0) :
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, (∀ i ∈ S, (A *ᵥ g) i = 0) ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧
        ∑ j, |g j| ≤ (((2 * Δ + 1) ^ (2 ^ d - 1) : ℕ) : ℤ)) ∧ gs.sum = y := by sorry

end IDPDilation
