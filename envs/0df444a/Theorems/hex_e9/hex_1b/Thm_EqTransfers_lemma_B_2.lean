-- Prove2me | Theorems.hex_e9.hex_1b.Thm_EqTransfers_lemma_B_2
-- name    : EqTransfers.lemma_B_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:15.486811+00:00
-- url     : https://prove2.me/theorems/e91b18a9-9863-56bc-96f4-1b238e0b8583
-- title:
--   Lemma B.2 — ∂SW(π)/∂π_i(a_i) = Σ_j E_{a′∼π}[U_j(a_i, a′_{−i})]
-- statement:
--   For every finite game with real utilities, every strategy profile $\pi$, player $i$ and action $a_i\in A_i$,
--   $$\frac{\partial SW(\pi)}{\partial\pi_i(a_i)}=\sum_{j=1}^N\mathbb E_{a'\sim\pi}[U_j(a_i,a'_{-i})],$$
--   where $SW$ is the polynomial (3.1) $\sum_a(\sum_jU_j(a))\prod_k\pi_k(a_k)$ on all of $\times_i\mathbb R^{A_i}$ and the partial derivative is its genuine derivative.
--
--   Differences from the source:
--   - generalization: Appendix B setting (polymatrix game, utilities in [0,1]) → any finite game with real utilities; reason: the proof (pp. 32–33) only differentiates the multilinear polynomial; the paper's games are instances
--   - encoding: ∂SW(π)/∂π_i(a_i) → gradSW u π i a_i, the Fréchet derivative of the polynomial (3.1) at π along e_{i,a_i}; reason: this is the partial derivative the proof computes
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma B.2, p. 32

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma B.2** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma B.2, p. 32). For any strategy profile `π`, any player `i` and action
`a_i ∈ A_i`, `∂SW(π)/∂π_i(a_i) = ∑_{j=1}^N E_{a'∼π}[U_j(a_i, a'_{-i})]`.

**Formalization Note.** `∂SW(π)/∂π_i(a_i)` is `gradSW u π i a_i`, the Fréchet derivative of the
polynomial `SW` on the whole space `×_i ℝ^{A_i}` in the direction `e_{i,a_i}` (not defined by this
formula). Stated for every finite game with real utilities. -/
theorem lemma_B_2 (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (hπ : AGT.IsMixedProfile π) (i : Fin N) (a : S i) :
    gradSW u π i a = ∑ j, AGT.expectedPayoff u (unilDev π i a) j := by sorry

end EqTransfers
