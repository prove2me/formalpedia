-- Prove2me | Theorems.hex_e6.hex_78.Thm_IncoherentPurity_Adaptive_tilt_representation
-- name    : IncoherentPurity.Adaptive.tilt_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:50:15.083656+00:00
-- url     : https://prove2.me/theorems/e67895bc-5f95-4dae-b023-ddbbb4d9d811
-- title:
--   Likelihood-ratio representation of adaptive incoherent protocols
-- statement:
--   **Likelihood-ratio (tilt) representation of an adaptive incoherent protocol.**
--
--   Let $d\ge1$ and let $(B_1,\dots,B_{D})$, with $D=d^2-1$, be an orthonormal basis of the traceless Hermitian $d\times d$ matrices (an *encoding*). For $\theta\in\mathbb R^{D}$ write
--   $$\rho_\theta=\frac Id+\sum_iθ_iB_i .$$
--   Fix an adaptive incoherent protocol $\mathcal P$, a number of copies $N$, and let $\rho_0=I/d$. A history $h$ consists of the shared seed and the outcomes observed so far. Then there are vectors $c_t(h)\in\mathbb R^{D}$, for $t\ge0$, with the following properties.
--
--   1. Each $c_t$ is measurable and depends only on the seed and the first $t+1$ outcomes.
--   2. Each $c_t(h)$ is the coordinate vector of $d\,\sigma_t-I$ for a density matrix $\sigma_t$, that is,
--   $$I+\sum_ic_{t,i}(h)B_i\succeq0 .$$
--   3. Under the null transcript law (the protocol run on $\rho_0$), every coordinate of $c_t$ is a martingale difference for $t<N$: $\mathbb E[g\,c_{t,i}]=0$ for every bounded measurable $g$ that depends only on the first $t$ outcomes.
--   4. For every $\theta$ such that $\rho_\theta$ is a density matrix, the transcript law under $\rho_\theta$ has density
--   $$\prod_{t<N}\bigl(1+\langle c_t(h),\theta\rangle\bigr)$$
--   with respect to the transcript law under $\rho_0$.
--
--   This is the general-POVM form of the learning-tree likelihood formula of Chen–Huang–Li–Liu: for a rank-one outcome $x_t$ one has $\sigma_t=x_tx_t^\dagger$, and the factor is $1+d\,x_t^\dagger\Delta_\theta x_t$. It turns every lower bound for adaptive incoherent protocols near the maximally mixed state into a statement about products of tilts with adapted, centred increments.
--
--   **Formalization Note.** For a general POVM on an arbitrary measurable outcome space, $\sigma_t$ is the density of the effect measure with respect to its trace. The Born law depends linearly on $\rho$, which is what makes the tilt affine in $\theta$.
-- source:
--   Chen, Huang, Li, Liu, Tight bounds for quantum state certification with incoherent measurements, FOCS 2022, arXiv:2204.07155v2, Definition 2.2 and Eq. (16), p.15; general POVM form as in pinned source Appendix A, PDF p.24-25

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Likelihood-ratio (tilt) representation of an adaptive incoherent protocol around the
maximally mixed state. CLHL22 (arXiv:2204.07155v2) Definition 2.2 and eq. (16), p.15:
for a learning tree, `p_ρ(leaf) = ∏ᵢ ωᵢ d xᵢ†ρxᵢ`, so the likelihood ratio of
`ρ = (I + εM)/d` against `I/d` is `∏ᵢ (1 + ε xᵢ†Mxᵢ)`; for general (continuous-outcome)
POVMs the rank-one vectors `xᵢxᵢ†` are replaced by the normalized Radon–Nikodym density
`σ_t` of the effect measure w.r.t. its trace (pinned source, Appendix A, PDF p.24–25).
Here `c t h` are the coordinates of `d σ_t - I` in the encoding basis (so `I + Σ cᵢBᵢ = dσ_t ⪰ 0`),
`c t` depends only on the seed and the first `t+1` outcomes, it is a martingale difference
under the null transcript law, and for every valid `ρ_θ = I/d + Σ θᵢBᵢ` the transcript law is
the null law tilted by `∏_{t<N} (1 + ⟨c_t, θ⟩)`. -/
theorem tilt_representation {d : ℕ} (hd : 0 < d) (E : Encoding d) (P : Protocol d) (N : ℕ)
    (ρ₀ : State d) (hρ₀ : ρ₀.val = (1 / (d : ℝ)) • (1 : Op d)) :
  ∃ c : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d),
    (∀ t, Measurable (c t)) ∧
    (∀ t h, c t h = c t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ())) ∧
    (∀ t h, ((1 : Op d) + perturbation E (c t h)).PosSemidef) ∧
    (∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * c t h i ∂(transcriptLaw P ρ₀ N) = 0) ∧
    (∀ θ (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)),
      transcriptLaw P ⟨encoded E θ, hρ⟩ N =
        (transcriptLaw P ρ₀ N).withDensity
          (fun h => ∏ t ∈ Finset.range N, ENNReal.ofReal (1 + dot (c t h) θ))) := by sorry

end IncoherentPurity.Adaptive
