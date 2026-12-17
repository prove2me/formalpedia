-- Prove2me | Theorems.hex_ee.hex_8a.Thm_FTQLPhases_proposition_2
-- name    : FTQLPhases.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:24.540923+00:00
-- url     : https://prove2.me/theorems/ee8a776b-ead4-5465-8897-246dc34076fc
-- title:
--   Proposition 2 — $L_\lambda$ is a parametrized class of noise (Definition 5)
-- statement:
--   The class of local stochastic noise $L_\lambda$ satisfies Definition 5: its members are channels; $L_\kappa\subseteq L_\tau$ for $\kappa\le\tau$; $L_\lambda\subseteq L_\tau$ for some $\lambda>0$; and $L_{\tau_1}\circ L_{\tau_2}\subseteq L_{\tau_1+\tau_2}$. Moreover the last inclusion holds for all $\tau_1,\tau_2\ge0$.
--
--   Differences from the source:
--   - reading: Definition 5 properties 1 and 3, for all κ ≤ τ N_κ ⊆ N_τ, and N_τ1 ∘ N_τ2 ⊆ N_τ1+τ2 for τ1, τ2 > 0 → property 1 for 0 ≤ κ ≤ τ < 1; property 3 for τ1, τ2 > 0 with τ1 + τ2 < 1; reason: noise strengths lie in [0, 1) (p. 6; the proof of Proposition 2 uses 0 ≤ κ ≤ τ); Definition 5 indexes classes by τ ∈ (0,1)
--   - generalization: Proposition 2 (Definition 5 for τ ∈ (0,1)) → in addition L_τ1 ∘ L_τ2 ⊆ L_τ1+τ2 for all τ1, τ2 ≥ 0; reason: L_λ is defined by the same inequality for every λ; the extra conjunct contains the Definition 5 case τ1 + τ2 < 1
--   - encoding: decompositions N = Σ_α pr(α) Φ_α → finite decompositions with a Kraus representation of each Φ_α; reason: terms of equal support can be merged into one channel of that support
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Proposition 2, p. 28 (Appendix B)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Proposition 2, p. 28 (Appendix B).
The first conjunct is Definition 5 for `λ ↦ L_λ` (property 3 there for `τ₁ + τ₂ < 1`); the second
conjunct is property 3 for all `τ₁, τ₂ ≥ 0` (a generalization, `L_λ` being defined by the same
inequality for every `λ`).
-/

open Matrix

namespace FTQLPhases

/-- **Proposition 2.** The class of local stochastic noise `L_λ` satisfies Definition 5; moreover
`L_{τ₁} ∘ L_{τ₂} ⊆ L_{τ₁+τ₂}` for all `τ₁, τ₂ ≥ 0`. -/
theorem proposition_2 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] :
    IsParametrizedClass (V := V) (d := d) (fun τ k => LocStoch τ) ∧
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → ∀ k,
      ∀ N₁ ∈ LocStoch (V := V k) (d := d) τ₁, ∀ N₂ ∈ LocStoch (V := V k) (d := d) τ₂,
        N₁ ∘ N₂ ∈ LocStoch (V := V k) (d := d) (τ₁ + τ₂) := by sorry

end FTQLPhases
