-- Prove2me | Theorems.hex_f2.hex_81.Thm_EqTransfers_theorem_7_6
-- name    : EqTransfers.theorem_7_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:05:09.41761+00:00
-- url     : https://prove2.me/theorems/f281583e-c004-5413-9671-d82862ebd5dd
-- title:
--   Theorem 7.6 — CM-SETE: NE with correlated punishments, support under Σ E[U_i] ≥ Σ ṽ_i, and the Corollary 7.3 analogue
-- statement:
--   In a finite game with utilities in $[0,1]$:
--
--   1. A correlated minimax punishment system exists (after a decline by $i$, a lottery on $A_{-i}$ attaining $\tilde v_i$). For every CM-SETE $(\pi,\tau)$ and every such system, all players accepting is a Nash equilibrium of the augmented game with correlated continuation after a deviation.
--   2. For every profile $\pi$ with $\sum_i\mathbb E_{a\sim\pi}[U_i(a)]\ge\sum_i\tilde v_i$ (7.6) there is $\tau$ such that $(\pi,\tau)$ is a CM-SETE.
--   3. The analogue of Corollary 7.3 holds:
--      1. every profile whose welfare is at least that of the worst Nash equilibrium is supported as a CM-SETE;
--      2. a CM-SETE exists;
--      3. every socially optimal profile is supported as a CM-SETE.
--
--   Differences from the source:
--   - reading: Nash equilibrium of the augmented game when correlated strategies are allowed in the continuation following a deviation → IsCorrBindingOfferNE with a correlated minimax punishment system (a lottery on A_{−i} attaining ṽ_i), whose existence is asserted too; reason: same model as Theorem 7.2 with ṽ_i as the continuation value (p. 23)
--   - reading: “the analogue of Corollary 7.3 also holds for CM-SETE” → its three clauses with CM-SETE: welfare ≥ some Nash equilibrium's implies support; existence; socially optimal profiles supported; reason: the statement of Corollary 7.3 with ṽ_i (p. 23)
--   - encoding: π̂_{−i} ∈ Δ_{A_{−i}} → a lottery on ∀ j : {j // j ≠ i}, S j; reason: Lean convention
--   - encoding: players [N], finite action sets A_i → players Fin N, finite nonempty types S i (Δ_{A_i} nonempty), utilities in [0,1] as IsUnitGame; reason: Lean convention; same instances
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Theorem 7.6, p. 23

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_3a.hex_f9.Def_EqTransfers_Mediated

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Theorem 7.6** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Theorem 7.6, p. 23). Any CM-SETE `(π, τ)` is a Nash equilibrium of the
augmented game when correlated strategies are allowed in the continuation following a
deviation. Moreover, for any strategy profile `π` with `∑_i E_{a∼π}[U_i(a)] ≥ ∑_i ṽ_i` (7.6),
there exists `τ ∈ ℝ^N` such that `(π, τ)` is a CM-SETE. Consequently, the analogue of
Corollary 7.3 also holds for CM-SETE.

**Formalization Note.** Any finite game with utilities in `[0,1]`. First clause as in
Theorem 7.2 with correlated punishments on `A_{-i}` attaining `ṽ_i`. The analogue of
Corollary 7.3 is the last three clauses: welfare at least that of some (equivalently, the worst)
Nash equilibrium implies support; CM-SETE exists; every socially optimal profile is supported. -/
theorem theorem_7_6 (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u) :
    (∀ (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ), IsCMSETE u π τ →
      (∃ cpun : ∀ i : Fin N, (∀ j : {j : Fin N // j ≠ i}, S j) → ℝ,
          IsCorrMinimaxPunishment u cpun) ∧
        ∀ cpun : ∀ i : Fin N, (∀ j : {j : Fin N // j ≠ i}, S j) → ℝ,
          IsCorrMinimaxPunishment u cpun → IsCorrBindingOfferNE u π τ cpun) ∧
    (∀ π : ∀ i, S i → ℝ, AGT.IsMixedProfile π →
      ∑ i, corrValue u i ≤ ∑ i, AGT.expectedPayoff u π i →
        ∃ τ : Fin N → ℝ, IsCMSETE u π τ) ∧
    (∀ π : ∀ i, S i → ℝ, AGT.IsMixedProfile π →
      (∃ σ : ∀ i, S i → ℝ, AGT.IsMixedNash u σ ∧ socialWelfare u σ ≤ socialWelfare u π) →
        ∃ τ : Fin N → ℝ, IsCMSETE u π τ) ∧
    (∃ (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ), IsCMSETE u π τ) ∧
    (∀ π : ∀ i, S i → ℝ, AGT.IsMixedProfile π →
      (∀ π' : ∀ i, S i → ℝ, AGT.IsMixedProfile π' → socialWelfare u π' ≤ socialWelfare u π) →
        ∃ τ : Fin N → ℝ, IsCMSETE u π τ) := by sorry

end EqTransfers
