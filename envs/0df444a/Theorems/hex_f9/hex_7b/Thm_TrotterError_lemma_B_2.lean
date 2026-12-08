-- Prove2me | Theorems.hex_f9.hex_7b.Thm_TrotterError_lemma_B_2
-- name    : TrotterError.lemma_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:46.189079+00:00
-- url     : https://prove2.me/theorems/f97b4106-f742-5e71-a952-46f7e4fcb2a9
-- title:
--   Lemma B.2 — an iterated integral of a monomial equals c·τ^{p₁+⋯+p_Γ+Γ} (corrected: outer limit τ, not t)
-- statement:
--   For exponents $p_1,\dots,p_\Gamma\in\mathbb N$ and any choice of upper limits $\tau_{<\gamma}\in\{\tau,\tau_1,\dots,\tau_{\gamma-1}\}$ there is $c\in\mathbb R$ with
--   $$\int_0^\tau d\tau_1\cdots\int_0^{\tau_{<\Gamma}}d\tau_\Gamma\;\tau_1^{p_1}\cdots\tau_\Gamma^{p_\Gamma}=c\,\tau^{p_1+\dots+p_\Gamma+\Gamma}\quad\text{for all }\tau\in\mathbb R,$$
--   and this function of $\tau$ is $O(\tau^{p_1+\dots+p_\Gamma+\Gamma})$.
--
--   Differences from the source:
--   - correction: (178): the integral with outer limit τ equals c t^{p_1+⋯+p_Γ+Γ} → = c τ^{p_1+⋯+p_Γ+Γ}; reason: notation typo: the left side depends on τ only (its outermost limit is τ, see (177) and the proof (179)); t never occurs in it
--   - generalization: Γ ≥ 1 summands (a monomial τ_1^{p_1}⋯τ_Γ^{p_Γ}) → every Γ ∈ ℕ (Γ = 0 is the empty integral 1 = 1·τ^0); reason: the case Γ = 0 is trivially true; Γ ≥ 1 is the paper's statement
--   - encoding: τ_<γ ∈ {τ, τ_1, …, τ_{γ−1}} → a choice `lim j ≤ j` per variable (0 means τ, k ≥ 1 means τ_k); oriented interval integrals; reason: one-to-one with the paper's choices; ∫_0^τ is oriented for τ < 0 as in the paper
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Lemma B.2, p. 49

import Definitions.hex_45.hex_71.Def_TrotterError_NestedIntegral

namespace TrotterError

/-- **Lemma B.2** (Integration of a monomial), arXiv:1912.08854v3, p. 49: for exponents
`p_1, …, p_Γ` and any choice of upper limits `τ_<γ ∈ {τ, τ_1, …, τ_{γ−1}}`,
`∫_0^τ dτ_1 ⋯ ∫_0^{τ_<Γ} dτ_Γ τ_1^{p_1} ⋯ τ_Γ^{p_Γ} = c τ^{p_1+⋯+p_Γ+Γ} = O(τ^{p_1+⋯+p_Γ+Γ})`
for a constant `c` depending only on the `p_γ` (and the choice of limits). -/
theorem lemma_B_2 (Γ : ℕ) (lim : (j : Fin Γ) → Fin (j.val + 1)) (p : Fin Γ → ℕ) :
    ∃ c : ℝ, (∀ τ : ℝ, nestedInt Γ lim p τ = c * τ ^ ((∑ j, p j) + Γ)) ∧
      OrderCond (nestedInt Γ lim p) ((∑ j, p j) + Γ) := by sorry

end TrotterError
