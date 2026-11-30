-- Prove2me | Theorems.hex_cb.hex_06.Thm_NeuroSymbolicRLHF_hilbertDist_gibbs_ref
-- name    : NeuroSymbolicRLHF.hilbertDist_gibbs_ref
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T04:48:21.562746+00:00
-- url     : https://prove2.me/theorems/cb0609a4-a9db-44e2-bdf0-b274adc35c57
-- title:
--   Specialisation: the Hilbert distance the aligned policy has travelled from
-- statement:
--   Specialisation: the Hilbert distance the aligned policy has travelled from
--   the SFT reference is exactly `oscil r / β`.
--
--   ```lean
--   theorem NeuroSymbolicRLHF.hilbertDist_gibbs_ref{β : ℝ} (hβ : 0 < β) {ref r : ι → ℝ} (href : IsPosProb ref) :
--       hilbertDist (gibbs β ref r) ref = oscil r / β := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Speculative/AutoResearch/RLHFHilbertIsometry.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Speculative/AutoResearch/RLHFHilbertIsometry.lean#L193

-- Thm stub generated from Speculative/AutoResearch/RLHFHilbertIsometry.lean
import Mathlib
import Definitions.hex_8a.hex_1a.Def_Speculative_AutoResearch_NeuroSymbolicRLHFObjective
import Definitions.hex_22.hex_da.Def_Speculative_AutoResearch_RLHFHilbertIsometry
/-
# RLHF as an isometry of the Hilbert projective metric

This file continues the neurosymbolic RLHF / PPO-ptx research thread of
`Speculative/AutoResearch/NeuroSymbolicRLHFObjective.lean`, whose definitions
(`tiltZ`, `gibbs`, `freeEnergy`, `rlhfObj`, `klDivFin`) are reused verbatim.

The InstructGPT objective

  `Objective(p) = 𝔼_p[RM] - β · KL(p ‖ p_SFT) + γ · 𝔼_{pre}[log p]`

has, for `γ = 0`, the exponentially tilted maximiser `gibbs β ref r`.  The
catalog already knows that tilting is a *transitive group action* of the reward
space on the open simplex (a torsor structure).  Here we upgrade that algebraic
statement to a **metric** one, bridging information theory with the projective
geometry of Birkhoff and Hilbert:

* **Level 0.** Elementary theory of the oscillation seminorm
  `oscil f = max f - min f` (translation invariance, positive homogeneity,
  comparison with the sup-norm).
* **Level 1 (main theorem, `hilbertDist_gibbs`).**  The tilt map is an *exact
  isometry*, with scale factor `1/β`:
  `d_H (π_β(r₁), π_β(r₂)) = oscil (r₁ - r₂) / β`.
  In particular the RLHF torsor action of `(ℝ^ι/ℝ·1, oscil)` on the open
  simplex equipped with the Hilbert projective metric is by isometries, and
  `d_H (π_β(r), ref) = oscil r / β`.
* **Level 2 (`tvDist_le_expm1_hilbertDist`).**  A Hilbert-metric bound controls
  total variation, giving the quantitative reward-model-misspecification bound
  `‖π_β(r₁) - π_β(r₂)‖_TV ≤ exp(oscil (r₁ - r₂)/β) - 1`:
  KL-regularisation with large `β` makes the aligned policy insensitive to
  reward-model error.
* **Level 3 (`rlhf_reward_hacking_regret`).**  Optimising a *proxy* reward `r̂`
  loses at most `2‖r - r̂‖_∞` of the true KL-regularised value — an explicit
  reward-hacking (Goodhart) bound.

No `sorry`, no `native_decide`.
-/

open Finset Real BigOperators

noncomputable section

open NeuroSymbolicRLHF

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## Level 0: the oscillation seminorm -/









/-! ## Level 1: the Hilbert projective metric and the tilt isometry -/

theorem NeuroSymbolicRLHF.hilbertDist_gibbs_ref{β : ℝ} (hβ : 0 < β) {ref r : ι → ℝ} (href : IsPosProb ref) :
    hilbertDist (gibbs β ref r) ref = oscil r / β := by sorry
