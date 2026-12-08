-- Prove2me | Theorems.hex_ff.hex_ff.Thm_AntiSymCheap_lemma_9
-- name    : AntiSymCheap.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:35.994179+00:00
-- url     : https://prove2.me/theorems/ffff4266-698e-5299-b2e9-eb45465603fb
-- title:
--   Lemma 9: $T([n])=\sum_{i<j}P_{(i,j)}$ acts on the $\lambda$-isotypic component as the content sum $c(\lambda)$
-- statement:
--   For every partition $\lambda\vdash_d n$ and every $|\psi\rangle$ with $\Pi_\lambda|\psi\rangle=|\psi\rangle$: $T([n])|\psi\rangle=c(\lambda)|\psi\rangle$ (Eq. (44)). Here $c(\lambda)=\sum_{\square\in\lambda}(\text{column}(\square)-\text{row}(\square))$.
--
--   Differences from the source:
--   - encoding: qudits numbered 1, …, n → qudits numbered 0, …, n−1 (Fin n); reason: Lean convention; every instance is the same
--   - generalization: "a state in the λ-isotypic component" → every vector ψ with Π_λψ = ψ; reason: the claim is linear; unit vectors are a special case
--   - encoding: "in the λ-isotypic component" (U_schur ψ ∈ V_λ ⊗ W_λ) → Π_λψ = ψ, Π_λ the published isotypic projector (central character idempotent); reason: the isotypic component does not depend on U_schur (footnote 2) and is the range of this projector
-- source:
--   arXiv:2610.06737v1, Lemma 9, p. 16

import Mathlib
import Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl

/-!
# Lemma 9

arXiv:2610.06737v1, Lemma 9, p. 16.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Lemma 9 (p. 16, Eq. (44)): if `|ψ⟩` is in the `λ`-isotypic component of `(ℂ^d)^{⊗n}`
(`Π_λ|ψ⟩ = |ψ⟩`), then `T([n])|ψ⟩ = c(λ)|ψ⟩` with `T([n]) = Σ_{i<j} P_{(i,j)}` and `c(λ)` the
content sum. -/
theorem lemma_9 (d n : ℕ) (μ : Partition d n) (ψ : Vec d n)
    (hψ : isotypicProjector μ *ᵥ ψ = ψ) :
    transpositionSum d (Finset.univ : Finset (Fin n)) *ᵥ ψ = (contentSum μ.val : ℂ) • ψ := by sorry

end AntiSymCheap
