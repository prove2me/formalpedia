-- Prove2me | Theorems.hex_f9.hex_6f.Thm_QCircuitGrowth_eq_13
-- name    : QCircuitGrowth.eq_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:51.103802+00:00
-- url     : https://prove2.me/theorems/f96f64dc-a49a-5751-9514-640dd1125635
-- title:
--   Eq. (13) — word length is subadditive along the walk (corrected: increment $h_{k_1+1}\cdots h_{k_1+k_2}$)
-- statement:
--   Let $S\subseteq SU(2^n)$ be a gate set, $C$ the word length with respect to $S$, and $h_1,h_2,\ldots\in S$. For all $k_1,k_2\ge0$,
--
--   $$C(h_1\cdots h_{k_1+k_2})\le C(h_1\cdots h_{k_1})+C(h_{k_1+1}\cdots h_{k_1+k_2}).$$
--
--   The last term has the same law as $C(g_{k_2})$ when the $h_i$ are i.i.d., so $k\mapsto C(g_k)$ is the subadditive process to which Kingman's theorem applies in the proof sketch of Eq. (12).
--
--   Differences from the source:
--   - correction: C(g_{k_1+k_2}) ≤ C(g_{k_1}) + C(g_{k_2}) with g_k = h_1⋯h_k → C(h_1⋯h_{k_1+k_2}) ≤ C(h_1⋯h_{k_1}) + C(h_{k_1+1}⋯h_{k_1+k_2}); reason: false pathwise as printed: for a ∈ S (so a⁻¹ ∈ S) and b, b′ ∈ S with b b′ ≠ 𝟙 (they exist: otherwise S is a single element b with b² = 𝟙 and ⟨S⟩ is finite, not dense), h = (a, a⁻¹, b, b′), k_1 = k_2 = 2 gives C(g_4) = C(b b′) ≥ 1 > 0 = C(g_2) + C(g_2); under the uniform step law this path has positive probability, so the printed relation also fails almost surely; the corrected increment form is the subadditive process Kingman's theorem needs (DISPROOF.md)
--   - generalization: S a finite universal gate set with S = S⁻¹ → S an arbitrary subset of SU(2^n); reason: subadditivity of word length holds for every set S; specializes to the paper's S
--   - encoding: h_1, h_2, … (1-indexed) → h : ℕ → SU(2^n) with h 0 = h_1; reason: index shift only
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → every n ∈ ℕ; reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Eq. (13), p. 2

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_50.hex_26.Def_QCircuitGrowth_Discrete

namespace QCircuitGrowth

/-- Eq. (13), corrected indexing (arXiv:2205.05668v1, p. 2). For a gate set `S ⊆ SU(2^n)` and steps
`h₁, h₂, … ∈ S`, the word length is subadditive along the walk:
`C(h₁ ⋯ h_{k₁+k₂}) ≤ C(h₁ ⋯ h_{k₁}) + C(h_{k₁+1} ⋯ h_{k₁+k₂})`. -/
theorem eq_13 (n : ℕ) (S : Set (SUgrp n)) (h : ℕ → SUgrp n) (hS : ∀ i, h i ∈ S) (k₁ k₂ : ℕ) :
    wordLength S (walk h (k₁ + k₂)) ≤
      wordLength S (walk h k₁) + wordLength S (walkSegment h k₁ k₂) := by sorry

end QCircuitGrowth
