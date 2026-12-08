-- Prove2me | Theorems.hex_e0.hex_2a.Thm_OptDQI_lemma_E_1
-- name    : OptDQI.lemma_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:41.64463+00:00
-- url     : https://prove2.me/theorems/e02a6346-ada0-5c6c-8398-8d9aee8313d6
-- title:
--   Lemma E.1 — $|A\cap R_k|,\ |A\cap S_k|\le 2^{\dim A}$
-- statement:
--   Let $k$ be a positive integer, $d\ge0$, and $A$ a $d$-dimensional affine subspace of $\mathbb F_2^{2k}$. Then
--
--   $$
--   |A\cap R_k|\le 2^d,\qquad |A\cap S_k|\le 2^d.
--   $$
--
--   This is the first case ($d<k$) of the bound (97) on affine intersections of the Maiorana–McFarland set.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: a $d$-dimensional affine subspace $A$ of $\mathbb F_2^{2k}$ → a Mathlib `AffineSubspace` that is nonempty, with $\dim A$ the `finrank` of its direction; reason: Mathlib's affine subspaces include the empty one, which the paper's do not; nonemptiness is required, so the instances are the same
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 51, Lemma E.1, eq. (E1)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Lemma E.1 (arXiv:2510.10967v2, p. 51). For every positive integer $k$ and every nonempty affine
subspace $A \subseteq \mathbb F_2^{2k}$ of dimension $d$: $|A \cap R_k| \le 2^d$ and $|A \cap S_k| \le 2^d$. -/
theorem lemma_E_1 (k d : ℕ) (hk : 1 ≤ k) (A : AffineSubspace (ZMod 2) (V k))
    (hA : (A : Set (V k)).Nonempty) (hdim : Module.finrank (ZMod 2) A.direction = d) :
    ((A : Set (V k)) ∩ Rset k).ncard ≤ 2 ^ d ∧ ((A : Set (V k)) ∩ Sset k).ncard ≤ 2 ^ d := by sorry

end OptDQI
