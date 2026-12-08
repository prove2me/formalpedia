-- Prove2me | Theorems.hex_dc.hex_02.Thm_ParSparseBlossom_lemma_S14
-- name    : ParSparseBlossom.lemma_S14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:44.775933+00:00
-- url     : https://prove2.me/theorems/dc023754-e11e-5e7c-b86e-04317fee254c
-- title:
--   Lemma S14 — the surface-code detector graph has degree $\le12$ and $|B_e(r)|\le12\sqrt3\pi(1+2r/w_{\min})^3$
-- statement:
--   For the detector graph of the distance-$d$ rotated surface code with $r$ rounds of syndrome extraction (module `ParSparseBlossom.SurfaceCode`) and any positive edge weights $w$:
--   1. every vertex has degree at most $12$;
--   2. every edge has length at least $w_{\min}$;
--   3. for every edge $e$ and every real $r\ge0$, $|B_e(r)|\le12\sqrt3\pi(1+2r/w_{\min})^3$;
--   4. hence the locality condition $|B_e(r)|\le A(1+\Lambda r)^\Delta$ holds for every $e$ and every real $r\ge0$ with $A=12\sqrt3\pi$, $\Lambda=2/w_{\min}$, $\Delta=3$.
--
--   Differences from the source:
--   - reading: "the detector graph of the surface code" (no circuit printed; p. 3, Ref. [8]) → the detector graph of the r-round memory window built from Ref. [8]'s syndrome-extraction circuit, with X- and Z-error edges and one boundary vertex per detector (ParSparseBlossom.SurfaceCode); reason: the paper builds on Ref. [8] and prints no circuit; a Python mirror of this circuit gives maximum degree 12 at d = 5 (MODERATION_NOTES.md)
--   - generalization: weights w(e) = −log q_e rescaled to even integers (p. 4) → any positive weight function on the edges; reason: clauses 1 and 2 do not depend on the weights, and the ball bound uses only w(e) ≥ w_min; the paper's weights are an instance
--   - reading: "for every edge e ∈ E" and radius r (S87) → for every edge e and every real r ≥ 0; reason: the form used by Lemmas S13 and S15
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S14, p. 24

import Mathlib
import Definitions.hex_3e.hex_29.Def_ParSparseBlossom_SurfaceCode

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S14 (arXiv:2609.12262v1, p. 24), locality condition of the detector graph from the
surface code: for the detector graph of the distance-`d` rotated surface code with `nr` rounds and
any positive edge weights, (1) every vertex has degree at most `12`; (2) every edge has length at
least `w_min`; therefore (3) `|B_e(r)| ≤ 12√3π(1 + 2r/w_min)^3` for every edge `e` and `r ≥ 0`,
i.e. (4) the locality condition holds with `A = 12√3π`, `Λ = 2/w_min`, `Δ = 3`. -/
theorem lemma_S14 (d nr : ℕ) (w : Sym2 (SVert d nr) → ℝ) (hpos : (surfW d nr w).PosWeights) :
    (∀ v : SVert d nr, ((surfGraph d nr).neighborSet v).ncard ≤ 12) ∧
    (∀ e ∈ (surfGraph d nr).edgeSet, (surfW d nr w).wmin ≤ w e) ∧
    (∀ (e : (surfGraph d nr).edgeSet) (r : ℝ), 0 ≤ r →
      (((surfW d nr w).eball e r).ncard : ℝ) ≤
        12 * Real.sqrt 3 * Real.pi * (1 + 2 * r / (surfW d nr w).wmin) ^ 3) ∧
    (surfW d nr w).LocalityReal (12 * Real.sqrt 3 * Real.pi) (2 / (surfW d nr w).wmin) 3 := by sorry

end ParSparseBlossom
