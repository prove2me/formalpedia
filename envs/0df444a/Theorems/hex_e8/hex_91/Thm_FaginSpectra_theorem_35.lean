-- Prove2me | Theorems.hex_e8.hex_91.Thm_FaginSpectra_theorem_35
-- name    : FaginSpectra.theorem_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:07.797562+00:00
-- url     : https://prove2.me/theorems/e8918442-4fcf-54a3-bc34-5f26527c7337
-- title:
--   Theorem 35 (Book; corrected: NP with time $(l+1)^k$): $\mathrm{NP}\subsetneq\mathrm{NP}_1$
-- statement:
--   $\mathrm{NP}\subsetneq\mathrm{NP}_1$: every language in $\mathrm{NP}$ is in $\mathrm{NP}_1$, and some language (over some finite alphabet) is in $\mathrm{NP}_1$ but not in $\mathrm{NP}$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - encoding: NP ⊊ NP₁ → (∀ finite α, ∀ A, NP A → NP1 A) ∧ ∃ finite α and A with NP1 A ∧ ¬ NP A; reason: proper inclusion of classes of languages over finite alphabets
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 35, p. 71 (PDF 30)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 35 (Book; p. 71, PDF 30). `NP ⊊ NP₁`: every `NP` set is in `NP₁`, and some `NP₁` set
is not in `NP`. -/
theorem theorem_35 :
    (∀ (α : Type) [Finite α] (A : Set (List α)), NP A → NP1 A) ∧
    ∃ (α : Type) (_ : Finite α) (A : Set (List α)), NP1 A ∧ ¬ NP A := by sorry

end FaginSpectra
