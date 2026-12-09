-- Prove2me | Theorems.hex_f2.hex_41.Thm_DupuisDecoupling_Coding_lemma_2_8
-- name    : DupuisDecoupling.Coding.lemma_2_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:21.188815+00:00
-- url     : https://prove2.me/theorems/f241bcd3-19f3-5011-b8ac-e567c23e03fd
-- title:
--   Lemma 2.8: $\sqrt{|A|}\,\mathrm{op}_{A\to B}(|\psi\rangle^{AB})|\Phi\rangle^{AA'}=|\psi\rangle^{A'B}$
-- statement:
--   Let $|\psi\rangle^{AB}\in A\otimes B$, let $A'$ have the same dimension as $A$, and let $|\Phi\rangle^{AA'}=|A|^{-1/2}\sum_i|a_i\rangle|a'_i\rangle$ in the canonical bases. Then
--   $$\sqrt{|A|}\,\mathrm{op}_{A\to B}(|\psi\rangle^{AB})|\Phi\rangle^{AA'}=|\psi\rangle^{A'B}.$$
--
--   Differences from the source:
--   - encoding: A′ of equal dimension, canonical bases |a_i⟩, |a′_i⟩, and |ψ⟩^{A′B} → a bijection e : a ≃ a' matching the canonical bases; the left side is a vector of B ⊗ A′ and |ψ⟩^{A′B} is p ↦ ψ(e⁻¹ p.2, p.1); reason: equal dimension is the existence of such a bijection, and |ψ⟩^{A′B} is ψ with A relabelled A′ along it; the factor order is the label identification B ⊗ A′ = A′ ⊗ B
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 2.8, p. 28

import Mathlib
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Lemma 2.8,
p. 28 (PDF 40).

"Lemma 2.8. Let |ψ⟩^{AB} be any vector in A ⊗ B, let A′ be a system of equal dimension to A, and
let |Φ⟩^{AA′} = (1/√|A|) Σ_i |a_i⟩|a′_i⟩, where the |a_i⟩'s and |a′_i⟩'s are the canonical bases
of A and A′ respectively. Then, √|A| op_{A→B}(|ψ⟩^{AB})|Φ⟩^{AA′} = |ψ⟩^{A′B}."

`A′` has the same dimension as `A`; the bijection `e : a ≃ a'` matches the canonical bases
(`|a_i⟩ ↔ |a′_{e(i)}⟩`), and `|ψ⟩^{A′B}` is `ψ` with `A` relabelled `A′` through `e`. The left
side is a vector of `B ⊗ A′`.
-/

open Matrix
open scoped Kronecker

namespace DupuisDecoupling.Coding

/-- **Lemma 2.8.** `√|A| op_{A→B}(ψ)|Φ⟩^{AA′} = |ψ⟩^{A′B}`, as vectors of `B ⊗ A′`. -/
theorem lemma_2_8 {a a' b : Type} [Fintype a] [Fintype a'] [DecidableEq a'] (e : a ≃ a')
    (ψ : a × b → ℂ) :
    ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) • ((op ψ ⊗ₖ (1 : Matrix a' a' ℂ)) *ᵥ maxEntVec e) =
      fun p : b × a' => ψ (e.symm p.2, p.1) := by sorry

end DupuisDecoupling.Coding
