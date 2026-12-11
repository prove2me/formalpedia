-- Prove2me | Theorems.hex_eb.hex_2f.Thm_AHU_PathProblems_lemma_5_11
-- name    : AHU.PathProblems.lemma_5_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:23.358482+00:00
-- url     : https://prove2.me/theorems/eb2f414c-12e6-50d3-9447-1492de2801e0
-- title:
--   Lemma 5.11 — the $ij$th entry of $A_G^*$ is $c(v_i,v_j)$
-- statement:
--   Let $G=(V,E)$ be a directed graph with $V=\{v_1,\dots,v_n\}$. Let $l:V\times V\to S$ be a labeling into a closed semiring with $l(v_i,v_j)=0$ whenever $(v_i,v_j)\notin E$, and let $A_G$ be the $n\times n$ matrix with $ij$th entry $l(v_i,v_j)$. Then for all $i,j$ the $ij$th element of $A_G^*=\sum_{k\ge0}A_G^k$ (closure in $M_n$, with entrywise countable sums) is
--   $$c(v_i,v_j)=\sum_{\text{paths }p\text{ of }E\text{ from }v_i\text{ to }v_j}\text{label}(p).$$
--
--   Differences from the source:
--   - encoding: closed semiring (S, +, ·, 0, 1) with properties 1–5; countable sums of sequences a₁ + a₂ + ⋯ → Mathlib Semiring S with a countable-sum operation csum over countable index types and IsClosedSemiring (idempotent +, finite sums agree, reindexing along surjections, block associativity, two-sided distributivity over csum); reason: properties 1–3 are Semiring plus idempotence; a sum over a countable type is a sum of a sequence after reindexing, so the fields are exactly properties 4–5
--   - encoding: vertices v₁, …, v_n → Fin n (v_i ↦ i − 1); reason: 0-based indices
--   - encoding: directed graph G = (V, E) with labeling l : V × V → S, l(v_i, v_j) = 0 off E → edge relation E : Fin n → Fin n → Prop, l : Fin n → Fin n → S, hypothesis ∀ i j, ¬E i j → l i j = 0; paths as vertex lists, c(v, w) as csum over the countable type of paths of E from v to w; reason: the book's input and definitions of path label and cost (p. 197); self-loops allowed
--   - reading: the closure A*_G in the semiring M_n of Lemma 5.10 → cstar in Matrix (Fin n) (Fin n) S with entrywise countable sums; reason: the only countable sum that makes M_n a closed semiring (see Lemma 5.10); A⁰ = Iₙ, Aⁱ = A · Aⁱ⁻¹ agree with Mathlib's matrix powers
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 5.11, p. 202

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring
import Definitions.hex_e1.hex_be.Def_AHU_PathProblems_MatrixCSum
import Definitions.hex_0c.hex_4c.Def_AHU_PathProblems_DiPath
import Definitions.hex_ad.hex_ee.Def_AHU_PathProblems_PathCost

namespace AHU.PathProblems

universe u

/-- **Lemma 5.11 (AHU 1974, p. 202).** Let `G = (V, E)` be a directed graph with
`V = {v₁, …, v_n}` and `l : V × V → S` a labeling into a closed semiring with `l(v_i, v_j) = 0`
whenever `(v_i, v_j) ∉ E`, and let `A_G` be the `n × n` matrix whose `ij`th entry is
`l(v_i, v_j)`. Then the `ij`th element of the closure `A_G* = Σ_{k ≥ 0} A_Gᵏ` (in the semiring
`M_n` of Lemma 5.10) is `c(v_i, v_j)`, the sum of the labels of all paths from `v_i` to `v_j`. -/
theorem lemma_5_11 {S : Type u} [Semiring S] [CountableSum S] (hS : IsClosedSemiring S)
    {n : ℕ} (E : Fin n → Fin n → Prop) (l : Fin n → Fin n → S)
    (hl : ∀ i j, ¬ E i j → l i j = 0) (i j : Fin n) :
    cstar (labelMatrix l) i j = pathCost E l i j := by sorry

end AHU.PathProblems
