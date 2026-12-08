-- Prove2me | Theorems.hex_eb.hex_cb.Thm_SwapSchur_main_result_swap_complexity
-- name    : SwapSchur.main_result_swap_complexity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:01.545569+00:00
-- url     : https://prove2.me/theorems/ebcb7325-edad-503b-9b2f-34dcb5bb9a59
-- title:
--   Main result: unitary Schur sampling to diamond error ϵ with at most 4d̃M ln(6M/ϵ) = O(n min{n,d}³ log²(n/ϵ)) pairwise SWAP tests on every execution
-- statement:
--   For all $n,d\ge1$ and $0<\epsilon<1$, let $\tilde d=\min\{n,d\}$ and $M=\lceil 6n\tilde d^2\ln(4en/\epsilon)\rceil$. The SWAP-test implementation $\tilde{\mathcal A}$ of Algorithm 2 (error parameter $\epsilon/2$, cutoff $M$ calls, every call replaced by the SWAP-test protocol with $\eta=\epsilon/(2M)$):
--
--   1. approximates unitary Schur sampling: $\tfrac12\|\tilde{\mathcal A}-\mathcal E_{\rm Schur}\|_\diamond\le\epsilon$ (Eq. (103));
--   2. performs at most $4\tilde dM\ln(6M/\epsilon)$ pairwise SWAP tests on every execution (Eq. (104));
--   3. there is an absolute constant $C$ such that $4\tilde dM\ln(6M/\epsilon)\le C\,n\tilde d^3\ln^2(n/\epsilon)$ for all $n,d\ge2$ and $0<\epsilon<1$, i.e. the count is $O(n\min\{n,d\}^3\log^2(n/\epsilon))$ (Eq. (1)).
--
--   Differences from the source:
--   - reading: "using O(n min{n,d}³ log²(n/ϵ)) pairwise SWAP tests. This bound holds on every execution" (Eq. (1)) → clause 2, the explicit per-execution bound 4d̃M ln(6M/ϵ) of Eq. (104), and clause 3, ∃ C (quantified before n, d, ϵ) with 4d̃M ln(6M/ϵ) ≤ C n d̃³ ln²(n/ϵ) for n, d ≥ 2; reason: the proof supplies the explicit bound; the O(·) is stated with an absolute constant; Sec. VI B (p. 17) assumes n, d ≥ 2 for the count, and at n = 1 the right side ln²(1/ϵ) tends to 0 as ϵ → 1 while the left side does not
--   - reading: "error at most ϵ in diamond distance" → (1/2)‖Ã − E_Schur‖⋄ ≤ ϵ, written as: for every reference dimension m and density matrix ρ on ℂ^m ⊗ (ℂ^d)^{⊗n}, (1/2)‖(id ⊗ Ã)(ρ) − (id ⊗ E_Schur)(ρ)‖₁ ≤ ϵ; reason: Eqs. (99)-(103) use the halved diamond norm; the supremum over reference dimensions and density inputs is the diamond norm
--   - encoding: E_Schur(σ) = Σ_λ p_λ ω_λ ⊗ |η_λ⟩⟨η_λ| ⊗ |λ⟩⟨λ| (Eq. (18)) after the twirl → Σ_λ m(n,λ) M_λ Π_λ T(σ) Π_λ M_λ† ⊗ |λ⟩⟨λ| with M_λ the column projector (A19); label register Option(partition), never none; reason: equal on every input: M_λ acts on the λ-isotypic component as I ⊗ |η_λ⟩⟨η_λ| (Lemmas 3-4); |η_λ⟩ is not defined by fiat
--   - reading: "If an execution would require more than M calls, it terminates with a prescribed output" → such an execution outputs its current state without relabelling and the label none; reason: the paper does not fix the prescribed output; its error analysis holds for any output on these executions
--   - reading: "A contains a single qudit selected from B" → the smallest qudit of B; reason: any fixed choice; the initial uniformly random permutation makes all choices equivalent
--   - encoding: an execution of the protocol → a finite list of transcripts (weight of the classical random choices, product of the operators met, classical record); probabilities are Σ w Re tr(KσK†); qudits 0-based; reason: Lean convention; every classical choice and every outcome is enumerated, so the channel and all probabilities are the paper's
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Main result (Eq. (1); Sec. VI B, Eqs. (103)-(104)), p. 2 (proof pp. 17-18)

import Mathlib
import Definitions.hex_da.hex_ef.Def_SwapSchur_Protocols

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Main result** (Eq. (1), p. 2; proved in Sec. VI B as Eqs. (103)-(104), pp. 17-18),
arXiv:2610.02103v1. For every `n, d ≥ 1` and `0 < ϵ < 1`, with `d̃ = min{n, d}` and
`M = ⌈6 n d̃² ln(4en/ϵ)⌉`, the SWAP-test implementation `Ã` of Algorithm 2 (error parameter `ϵ/2`,
cutoff `M` calls, each call replaced by the SWAP-test protocol with `η = ϵ/(2M)`):
(i) approximates unitary Schur sampling to error `ϵ` in diamond distance,
`(1/2)‖Ã − E_Schur‖⋄ ≤ ϵ` (Eq. (103));
(ii) uses at most `4 d̃ M ln(6M/ϵ)` pairwise SWAP tests on every execution (Eq. (104));
(iii) `4 d̃ M ln(6M/ϵ) = O(n min{n, d}³ log²(n/ϵ))` with an absolute constant (for `n, d ≥ 2`). -/
theorem main_result_swap_complexity :
    (∀ n d : ℕ, 1 ≤ n → 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      DiamondClose (aTilde n d ε) (eSchur n d) ε ∧
      ∀ b ∈ aTildeRuns n d ε, (b.st.swaps : ℝ) ≤
        4 * (dTilde n d : ℝ) * (cutoffM n d ε : ℝ) * Real.log (6 * (cutoffM n d ε : ℝ) / ε)) ∧
    (∃ C : ℝ, ∀ n d : ℕ, 2 ≤ n → 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      4 * (dTilde n d : ℝ) * (cutoffM n d ε : ℝ) * Real.log (6 * (cutoffM n d ε : ℝ) / ε) ≤
        C * n * (dTilde n d : ℝ) ^ 3 * (Real.log (n / ε)) ^ 2) := by sorry

end SwapSchur
