-- Prove2me | Theorems.hex_7c.hex_bd.Thm_NeuroSymbolicRLHF_ptx_at_gibbs
-- name    : NeuroSymbolicRLHF.ptx_at_gibbs
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T04:49:06.738757+00:00
-- url     : https://prove2.me/theorems/7cbda617-d66f-4317-a86a-78f11070e6a7
-- title:
--   Exact PTX identity.
-- statement:
--   **Exact PTX identity.**  The pre-training log-likelihood of the aligned
--   policy equals that of the SFT reference, plus `(𝔼_pre[r] - F(β,r))/β`.
--
--   ```lean
--   theorem NeuroSymbolicRLHF.ptx_at_gibbs{β : ℝ} (hβ : 0 < β) {ref r pre : ι → ℝ} (href : IsPosProb ref)
--       (hpre : IsProb pre) :
--       ∑ i, pre i * Real.log (gibbs β ref r i)
--         = (∑ i, pre i * Real.log (ref i)) + ((∑ i, pre i * r i) - freeEnergy β ref r) / β := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Speculative/AutoResearch/RLHFFreeEnergyDuality.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Speculative/AutoResearch/RLHFFreeEnergyDuality.lean#L235

-- Thm stub generated from Speculative/AutoResearch/RLHFFreeEnergyDuality.lean
import Mathlib
import Definitions.hex_8a.hex_1a.Def_Speculative_AutoResearch_NeuroSymbolicRLHFObjective
import Definitions.hex_22.hex_da.Def_Speculative_AutoResearch_RLHFHilbertIsometry
/-
# Free-energy duality, annealing limits, and the exact PTX regression law

Second file of the neurosymbolic RLHF thread.  It builds on the catalog
definitions of `Speculative/AutoResearch/NeuroSymbolicRLHFObjective.lean`
(`tiltZ`, `gibbs`, `freeEnergy`, `rlhfObj`, `ptxTerm`) and on the oscillation
seminorm `oscil` introduced in `MachineLearning/RLHFHilbertIsometry.lean`.

Three independent layers, all about the *value function*
`F(β, r) = β log Z = max_p [𝔼_p r - β KL(p ‖ ref)]` of the InstructGPT
objective:

* **Level A — Legendre / Danskin duality (`hasDerivAt_freeEnergy`).**
  The directional derivative of the free energy with respect to the reward is
  the expectation of the direction under the *optimal* (tilted) policy:
  `d/dt|₀ F(β, r + t s) = 𝔼_{π_β(r)}[s]`.
  So the aligned policy is literally the gradient of the alignment value —
  an envelope theorem for RLHF.

* **Level B — annealing (thermodynamic limits).**
  Zero temperature: `max r + β log (min ref) ≤ F(β,r) ≤ max r`, hence
  `F(β,r) → max r` as `β → 0⁺` (reward maximisation, policy collapse).
  Infinite temperature: `0 ≤ F(β,r) - 𝔼_ref[r] ≤ (3/4)‖r‖_∞²/β` for
  `β ≥ ‖r‖_∞`, hence `F(β,r) → 𝔼_ref[r]` as `β → ∞` (the SFT model).
  Both limits come with explicit rates.

* **Level C — the exact PTX regression law (`ptx_at_gibbs`).**
  Evaluating the pre-training mix-in at the aligned policy gives the *identity*
  `𝔼_pre[log π_β(r)] = 𝔼_pre[log ref] + (𝔼_pre[r] - F(β,r))/β`.
  Hence RLHF regresses on the pre-training distribution exactly when the
  pre-training data scores below the free-energy level, and the regression is
  never worse than `γ · oscil r / β` — the same `1/β` scale that governs the
  Hilbert-metric drift of the policy itself.

No `sorry`, no `native_decide`.
-/

open Finset Real BigOperators Filter Topology

noncomputable section

open NeuroSymbolicRLHF

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## Level A: the free energy is the potential of the aligned policy -/



/-! ## Level B: annealing limits with explicit rates -/







/-! ## Level C: the exact PTX regression law -/

theorem NeuroSymbolicRLHF.ptx_at_gibbs{β : ℝ} (hβ : 0 < β) {ref r pre : ι → ℝ} (href : IsPosProb ref)
    (hpre : IsProb pre) :
    ∑ i, pre i * Real.log (gibbs β ref r i)
      = (∑ i, pre i * Real.log (ref i)) + ((∑ i, pre i * r i) - freeEnergy β ref r) / β := by sorry
