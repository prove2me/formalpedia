-- Prove2me | Theorems.hex_fd.hex_10.Thm_ParSparseBlossom_proposition_S10
-- name    : ParSparseBlossom.proposition_S10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:54.434149+00:00
-- url     : https://prove2.me/theorems/fd10bd37-162a-523b-911b-cd9e1dd415e7
-- title:
--   Proposition S10 — distinct $(d,b)_V$-clusters in the same set are disjoint when $b\ge d$
-- statement:
--   Let $G$ be a weighted graph and $D\subseteq V$. If $C$ and $C'$ are $(d,b)_V$-clusters in $D$ with $b\ge d$ and $C\ne C'$, then $C\cap C'=\emptyset$.
--
--   Differences from the source:
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Proposition S10, p. 22

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Proposition S10 (arXiv:2609.12262v1, p. 22), separation of vertex-induced clusters: if `C`,
`C'` are `(d, b)_V`-clusters in the same set `D` with `b ≥ d` and `C ≠ C'`, then `C ∩ C' = ∅`. -/
theorem proposition_S10 {V : Type*} (W : WGraph V) (D C C' : Set V) (d b : ℝ) (hdb : d ≤ b)
    (hC : W.VIsCluster D d b C) (hC' : W.VIsCluster D d b C') (hne : C ≠ C') :
    Disjoint C C' := by sorry

end ParSparseBlossom
