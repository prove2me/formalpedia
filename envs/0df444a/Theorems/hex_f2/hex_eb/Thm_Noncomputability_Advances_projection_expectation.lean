-- Prove2me | Theorems.hex_f2.hex_eb.Thm_Noncomputability_Advances_projection_expectation
-- name    : Noncomputability.Advances.projection_expectation
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:17:13.498331+00:00
-- url     : https://prove2.me/theorems/f2eb7407-3a9f-5341-956a-02ab180e6a7f
-- title:
--   Tensor-power projection expectations are squared projection norms
-- statement:
--   Let $\Pi$ be a Hermitian idempotent on a finite-dimensional bipartite space $E\otimes B$. For every integer $n\ge1$ and every complex vector $y$ on $E^{\otimes n}\otimes B^{\otimes n}$, group the registers of $\Pi^{\otimes n}$ in the same order. Then
--
--   $$
--   \langle y,\Pi^{\otimes n}y\rangle=\|\Pi^{\otimes n}y\|^2.
--   $$
--
--   This identifies the expectation in the overlap definition with the squared norm used in the optimization, without requiring $y$ to be normalized.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, lines 1939–1945 and 1956–1962.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances
open Nonadditivity.Channels
open scoped Matrix

theorem Noncomputability.Advances.projection_expectation {d e : ℕ} (P : Bipartite d e)
    (hP : P.IsHermitian) (hi : P * P = P) (n : ℕ)
    (y : PairWords (Fin d) (Fin e) (n+1) → ℂ) :
    let A := wordMatrix (n := n+1) (fun _ => P)
    star y ⬝ᵥ (A *ᵥ y) = ((∑ i, Complex.normSq ((A *ᵥ y) i) : ℝ) : ℂ) := by sorry
