-- Prove2me | Theorems.hex_fa.hex_26.Thm_QMACollapse_theorem_4_4
-- name    : QMACollapse.theorem_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:34.57632+00:00
-- url     : https://prove2.me/theorems/fa262143-96e2-504b-9528-c21326a5bac3
-- title:
--   Theorem 4.4: sequential repetition of quantum interactive search games, ε + negl ⇒ ε^ℓ + negl
-- statement:
--   For any quantum interactive search game $\Gamma$, any polynomial $\ell=\ell(\lambda)\ge1$ and any $\varepsilon(\lambda)\in[0,1]$: if for all QPT adversaries $\mathcal B$, $p_{\Gamma,\lambda}(\mathcal B)\le\varepsilon(\lambda)+\mathrm{negl}(\lambda)$, then for all QPT adversaries $\mathcal A$ against the $\ell$-sequentially-repeated game, $p^\ell_{\Gamma,\lambda}(\mathcal A)\le\varepsilon(\lambda)^\ell+\mathrm{negl}(\lambda)$. The negligible functions depend on the adversary.
--
--   Differences from the source:
--   - generalization: ℓ a polynomial → ℓ polynomially bounded (ℓ(λ) ≤ P(λ)); reason: the proof uses only ℓ ≤ poly(λ); polynomials are a special case
--   - encoding: polynomial-size quantum interactive circuit family V outputting x ∈ {0,1}^m ∪ {⊥} → a polynomial-size family of Watrous clients with output wires (flag, x), flag 0 meaning ⊥; reason: same games
--   - encoding: QPT parties, measurements, classical computation and messages → circuits over {H, CNOT, T} in the Watrous interaction model with deferred measurement; classical messages are messages the receiver decoheres; communication = 2 · rounds · message-register size; reason: standard equivalent model of quantum interactive protocols; polynomial overhead only
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Theorem 4.4, p. 16

import Mathlib
import Definitions.hex_fa.hex_92.Def_QMACollapse_SearchGame

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Theorem 4.4** (p. 16). For any quantum interactive search game `Γ`, any polynomially bounded
`ℓ = ℓ(λ) ≥ 1` and any `ε(λ) ∈ [0, 1]`: if every QPT adversary `B` has
`p_{Γ,λ}(B) ≤ ε(λ) + negl(λ)`, then every QPT adversary `A` against the `ℓ`-sequentially-repeated
game has `p^ℓ_{Γ,λ}(A) ≤ ε(λ)^ℓ + negl(λ)` (negligible functions depend on the adversary). -/
theorem theorem_4_4 (Γ : SearchGame) (hΓ : Γ.IsPolySize) (ℓ : ℕ → ℕ) (hℓ : PolyBound ℓ)
    (hℓ1 : ∀ lam, 1 ≤ ℓ lam) (ε : ℕ → ℝ) (hε : ∀ lam, 0 ≤ ε lam ∧ ε lam ≤ 1)
    (h : ∀ B : (lam : ℕ) → SGAdv Γ lam, IsQPTSGAdv Γ B →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, successProb Γ lam (B lam) ≤ ε lam + μ lam) :
    ∀ A : (lam : ℕ) → SeqAdv Γ (ℓ lam) lam, IsQPTSeqAdv Γ ℓ A →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
        seqSuccessProb Γ (ℓ lam) lam (A lam) ≤ ε lam ^ ℓ lam + μ lam := by sorry

end QMACollapse
