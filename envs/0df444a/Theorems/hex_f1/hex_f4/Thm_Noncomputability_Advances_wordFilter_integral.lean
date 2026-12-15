-- Prove2me | Theorems.hex_f1.hex_f4.Thm_Noncomputability_Advances_wordFilter_integral
-- name    : Noncomputability.Advances.wordFilter_integral
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:15:12.473728+00:00
-- url     : https://prove2.me/theorems/f1f4f93c-e40d-5c13-9a7b-4c6848b8fa85
-- title:
--   A polynomial approximation bound for tensor products of projections
-- statement:
--   Let $\Pi$ be an orthogonal projection on a finite-dimensional bipartite space. At length $n\ge1$ write $H=\sum_{i=1}^n(I-\Pi_i)$, where $\Pi_i$ acts on the $i$th pair. For each $0\le v<1$ there is a real polynomial $p$ of degree at most $\lfloor vn\rfloor$ such that every vector $y$ satisfies
--
--   $$
--   \|(p(H)-\Pi^{\otimes n})y\|^2
--   \le\frac{1+v}{1-v}
--   \exp\!\left(-n\int_0^v\ln\frac{1+x}{1-x}\,dx\right)\|y\|^2.
--   $$
--
--   The prefactor is independent of the length. The same polynomial works for every vector at the specified length.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, proof of Proposition 6, lines 2002–2049.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Noncomputability Noncomputability.Advances
open Polynomial
open scoped Matrix

theorem Noncomputability.Advances.wordFilter_integral {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B] (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (n : ℕ) (v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌊v * (n : ℝ)⌋₊ ∧ ∀ y : PairWords E B n → ℂ,
      ∑ i, ‖(wordFilter P p *ᵥ y) i - (wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤
        Real.exp (Real.log ((1+v)/(1-v)) -
          n * (∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) * ∑ i, ‖y i‖ ^ 2 := by sorry
