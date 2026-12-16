-- Prove2me | Theorems.hex_e0.hex_36.Thm_P10ExactDegreeResidueTheorem
-- name    : P10ExactDegreeResidueTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T22:26:11.840797+00:00
-- url     : https://prove2.me/theorems/e0362792-b548-594a-83de-25b1bd863b07
-- title:
--   Bounded modular residues detect an exact Boolean ANF degree layer
-- statement:
--   Let $A$ be a finite family of subsets of $\{0,\ldots,n-1\}$. For a subset $T$, define its binary code $c(T)=\sum_{i\in T}2^i$. Fix natural numbers $d,\delta,S$ with $\delta\le d$, and suppose that at most $S$ members of $A$ have size at most $d$. Write $A_\delta=\{T\in A:|T|=\delta\}$. Then
--
--   $$
--   A_\delta\ne\varnothing\quad\Longleftrightarrow\quad\exists\,1\le p\le 4(nS^2+1),\ \exists\,r\in\mathbb Z/p\mathbb Z:\quad \sum_{T\in A_\delta}\mathbf1_{c(T)\equiv r\ (\mathrm{mod}\ p)}\ne 0\quad\text{in }\mathbb F_2.
--   $$
--
--   Only the terms of degree at most $d$ are assumed sparse; there is no restriction on higher-degree terms. The modulus need not be prime. This is a bounded-residue test for whether one exact-degree layer is nonempty. It does not itself establish an efficient FBDD implementation or a standard bit-complexity bound.
-- source:
--   P10 low-degree sparse-FBDD research; an exact-degree consequence of the accepted bounded-modulus separation theorem https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 .

import Theorems.hex_20.hex_16.Thm_P10SparseModuloSeparationTheorem
open Finset

theorem P10ExactDegreeResidueTheorem {n : ℕ} (A : SparseBDD.Support n) (d δ S : ℕ) (hδ : δ ≤ d) (hcard : (A.filter fun T => T.card ≤ d).card ≤ S) : (A.filter (fun T => T.card = δ)).Nonempty ↔ ∃ p : ℕ, 1 ≤ p ∧ p ≤ SparseBDD.cap n S ∧ ∃ r : ZMod p, (∑ T ∈ A.filter (fun T => T.card = δ), if (SparseBDD.code T : ZMod p) = r then (1 : SparseBDD.F) else 0) ≠ 0 := by sorry
