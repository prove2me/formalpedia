-- Prove2me | Theorems.hex_fb.hex_12.Thm_SchmidtNonAdd_theorem_2
-- name    : SchmidtNonAdd.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:07.427405+00:00
-- url     : https://prove2.me/theorems/fb124785-e165-5e3b-8fd8-514985e5687f
-- title:
--   Theorem 2 — $\lfloor 1/\log_2(\alpha+1)\rfloor^{-1}\ge C^{(0,\infty)}_{c,IO}(\omega_\alpha)\ge\log_2(\alpha+1)$
-- statement:
--   Let $0<\alpha\le\sqrt2-1$. The sequence $\frac1n\log_2 r_c(\omega_\alpha^{\otimes n})$ converges, and its limit $C^{(0,\infty)}_{c,IO}(\omega_\alpha)$ satisfies
--   $$\Big\lfloor\frac1{\log_2(\alpha+1)}\Big\rfloor^{-1}\ \ge\ C^{(0,\infty)}_{c,IO}(\omega_\alpha)\ \ge\ \log_2(\alpha+1),$$
--   where $\lfloor x\rfloor$ is the largest integer not exceeding $x$.
--
--   Differences from the source:
--   - reading: C^(0,∞)_{c,IO}(ω_α), defined operationally in Eq. (8) (printed garbled) → regCoherenceCost ρ = lim_n (1/n) log₂ r_c(ρ^{⊗n}) (limUnder), with convergence of the sequence asserted; reason: the expression the proof bounds (Eq. (20)); Eq. (9), quoted from [23], identifies the zero-error IO cost with log₂ r_c; the paper's 'lim' presupposes existence
--   - encoding: minimum over pure-state ensembles {p_i, |ψ_i⟩} of max_i r(ψ_i) (Eqs. (2), (9)) → least k with ρ = Σ_a |v_a⟩⟨v_a| for a finite family of unnormalized vectors v_a, each of rank ≤ k (sInf over ℕ); reason: v_a = √p_a ψ_a; finite ensembles suffice (Carathéodory); the set is nonempty for every state, so the value is the same
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Theorem 2, p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Theorem 2 (p. 4), Eq. (19): for `0 < α ≤ √2 − 1` the sequence
`(1/n) log₂ r_c(ω_α^{⊗n})` converges, and its limit `C^(0,∞)_{c,IO}(ω_α)` satisfies
`⌊1/log₂(α+1)⌋^{−1} ≥ C^(0,∞)_{c,IO}(ω_α) ≥ log₂(α+1)`. -/
theorem theorem_2 (α : ℝ) (hα0 : 0 < α) (hα : α ≤ Real.sqrt 2 - 1) :
    Tendsto (cohCostSeq (omega α)) atTop (𝓝 (regCoherenceCost (omega α))) ∧
      1 / (⌊1 / Real.logb 2 (α + 1)⌋ : ℝ) ≥ regCoherenceCost (omega α) ∧
      regCoherenceCost (omega α) ≥ Real.logb 2 (α + 1) := by sorry

end SchmidtNonAdd
