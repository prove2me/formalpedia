-- Prove2me | Theorems.hex_e6.hex_28.Thm_CalibMechDesign_theorem_2
-- name    : CalibMechDesign.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:19.872471+00:00
-- url     : https://prove2.me/theorems/e628d838-47c2-5717-b375-8883ff561431
-- title:
--   Theorem 2 — calibrated and two-stage mechanisms implement the same outcomes (N = 1)
-- statement:
--   Suppose $N=1$. An outcome distribution $\vartheta\in\Delta(A\times\Theta\times\Omega)$ is implementable by an incentive compatible and individually rational calibrated mechanism $\varphi:\Theta\times\Omega\times[0,1]\to\Delta(A)$, i.e. $\vartheta(a,\theta,\omega)=\mu_0(\omega)f(\theta\mid\omega)\int_0^1\varphi(\theta,\omega,\varepsilon)(a)\,d\varepsilon$ with $\varphi\in M_{\rm cal}$, if and only if it is implementable by an incentive compatible and individually rational two-stage mechanism, i.e.
--   $$\vartheta(a,\theta,\omega)=\mu_0(\omega)f(\theta\mid\omega)\int_{\Delta(\Omega)}\alpha(a\mid\theta,\mu)\,\beta(d\mu\mid\omega)$$
--   for some Bayes plausible experiment $\beta:\Omega\to\Delta(\Delta(\Omega))$ (arbitrary, not necessarily finitely supported) and some measurable allocation rule $\alpha:\Theta\times\Delta(\Omega)\to\Delta(A)$ that is incentive compatible and individually rational, at every belief $\mu$ in the support of $\mu_0\otimes\beta$, for the agent of type $\theta$ who holds the belief $\propto\mu(\omega)f(\theta\mid\omega)$. Types may be correlated with the state.
--
--   Differences from the source:
--   - reading: β Bayes plausible: the distribution of posteriors has mean µ0 (footnote 19) → consistency form µ0(ω)β(D|ω) = ∫_D µ(ω) τ_β(dµ) for every ω and Borel D, τ_β = µ0 ⊗ β; reason: the text (PDF 14: µ is the designer's belief conditional on observing µ) and the proofs (PDF 41, 48) use the consistency of the labels, which implies the mean condition; under the mean-only reading the two-stage-to-calibrated direction fails (two states, β(·|ω1) = δ_µa, β(·|ω2) = δ_µb with mean µ0 and µa ≠ δ_ω1: the agent learns the state, not µa)
--   - reading: IC(θ,s*) and IR(θ,s*) for every signal s* on the support of π_φ, conditioning on (θ,s*) → for almost every signal (every state of positive prior and Lebesgue-a.e. ε), conditioning through a measurable posterior map T (disintegration of µ0 ⊗ λ along the signal, as in Appendix B); reason: conditional expectations given a continuous signal are defined only almost everywhere; for a calibrated structure with finite support this is every signal in the support
--   - encoding: constraints stated with the posterior belief ∝ µ(ω) f(θ|ω) → constraints multiplied by the nonnegative normalizing constant; a type with probability zero given the signal or belief is unconstrained; reason: its posterior is undefined (Bayes' rule with a zero denominator); no other instance changes
--   - encoding: Δ(Ω), Δ(A), ε ~ U[0,1] → points of stdSimplex (finite sets) with the subspace Borel σ-algebra; ε ∈ unitInterval with Lebesgue measure volume; reason: Lean convention; same objects
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Theorem 2, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

namespace CalibMechDesign

/-- **Theorem 2** (Two-stage and calibrated mechanisms; Doval and Smolin, Calibrated Mechanism
Design, arXiv:2512.17858v2, Theorem 2, p. 13 (PDF 14)). Suppose `N = 1`. An outcome distribution
`ϑ ∈ Δ(A × Θ × Ω)` is implementable by an incentive compatible and individually rational
calibrated mechanism if and only if it is implementable by an incentive compatible and
individually rational two-stage mechanism, i.e. iff
`ϑ(a,θ,ω) = µ0(ω) f(θ|ω) ∫_{Δ(Ω)} α(a|θ,µ) β(dµ|ω)` for some Bayes plausible
`β : Ω → Δ(Δ(Ω))` and IC and IR `α : Θ × Δ(Ω) → Δ(A)`.

**Formalization Note.**
* Calibrated side (`CalibImplementable`): `φ : Θ × Ω × [0,1] → Δ(A)` measurable in `ε ~ U[0,1]`,
  `ϑ(a,θ,ω) = µ0(ω) f(θ|ω) ∫₀¹ φ(θ,ω,ε)(a) dε`; IC(θ,s*) and IR(θ,s*) hold for almost every
  signal of the calibrated information structure `π_φ(ω,ε) = φ(·,ω,ε)`, conditioning through a
  posterior map (disintegration, Appendix B); the agent of type `θ` holds `∝ T(s)(ω) f(θ|ω)`.
* Two-stage side (`TwoStageImplementable`): `β` is any family of probability measures on the
  simplex (not finitely supported), Bayes plausible in the consistency form
  `µ0(ω) β(D|ω) = ∫_D µ(ω) τ_β(dµ)`; `α` is measurable; IC and IR hold at every belief in the
  topological support of `τ_β = µ0 ⊗ β`, for the belief `∝ µ(ω) f(θ|ω)` of type `θ`
  (footnotes 17, 41, 43).
* Types may be correlated with the state. Both directions are stated. -/
theorem theorem_2 {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] (M : Model Ω Θ A)
    (ϑ : A → Θ → Ω → ℝ) :
    CalibImplementable M ϑ ↔ TwoStageImplementable M ϑ := by sorry

end CalibMechDesign
