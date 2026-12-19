-- Prove2me | Theorems.hex_e2.hex_c0.Thm_PlaceboDiscontinuity_corollary_1_v2
-- name    : PlaceboDiscontinuity.corollary_1_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:29:20.28994+00:00
-- url     : https://prove2.me/theorems/e2c05976-b0b6-583a-b60c-b0a4ca308cf0
-- title:
--   Corollary 1 — consistency τ̂_pdd →p τ₀ (corrected: invertible limits, uniformly integrable design moments, W ⫫ D | U at the cutoff)
-- statement:
--   Corollary 1 (p. 28). Let Assumptions 1, 2, 3, 4, 5, 7a and 8 hold in the sharp design, with bridges satisfying equation (1) almost surely, $P(W\mid D=d^*,U)=P(W\mid D=d,U)$ for $d\in\mathcal D(\epsilon)$, an i.i.d. sample from the observable law of the model, invertible $\Gamma_{\pm,1}$, $\Psi_{\pm,1}$, and uniformly integrable conditional laws of $Y$, $W_j$, $Z_j$, $Z_jW_k$, $Z_jY$ given $D=d\in\mathcal D(\epsilon)$. If $nh_n\to\infty$ and $h_n\to0$, then $\hat\tau_{pdd}\to_p\tau_0$.
--
--   In addition it is assumed that each $W_j$ is integrable given $D=d^*$ and that $E[W_j\mid D=d^*]=\lim_{\epsilon\downarrow0}E[W_j\mid D=d^*+\epsilon]$ (the placebo outcome's conditional mean at the cutoff is its right limit $\beta^w_{+,0}$).
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: Assumption 2c (overlap): f(u) > 0 ⇒ f(a, d, z | u) > 0 → for d ∈ D(ε) the laws of U given D = d and given D = d* are mutually absolutely continuous; the treatment coordinate a is not imposed; reason: positivity of the densities near d*, including d* (p. 9), is what the proofs use to move almost-sure statements between D = d and D = d*; f(a, d, z | u) > 0 for both values of a contradicts the sharp design, where A is a function of D
--   - reading: exclusion (Assumption 2d) "almost surely" → for every d ∈ D(ε), z ∈ Z(ε) and u, almost surely in the noise given D = d, Z = z, U = u; reason: the pointwise conditional-law reading of "almost surely"
--   - reading: Assumption 3: η_a ⫫ (η_y, U) | D = d → for every u, the law of (η_y, η_a) given D = d, U = u is the product of the law of η_y given D = d, U = u and the law of η_a given D = d; reason: the pointwise form of the independence, used for each U = u in Lemma 1c and step (II) of the proof of Lemma 2 (p. 35)
--   - correction: Assumption 4: d ↦ E[Y(a, D, U, η_y) | D = d, U = u] continuous for d ∈ D(ε), which excludes d* → continuous on D(ε) ∪ {d*}, with the potential outcomes integrable there and Y(1) − Y(0) integrable given D = d*; reason: the proof of Lemma 2 (p. 36) takes the limits at d*; Remark 1 and Figure 2 say "continuous at the cutoff". Literally the statement fails: Y(1, d*, U, η_y) = 1 and Y(a, d, U, η_y) = 0 otherwise satisfies Assumption 4 with τ₀ = 1 while every observable jump is 0
--   - reading: Definition 1: "η_a does not exist" → A(d, z, u, η_a) = a(d) for a function a of d alone; reason: p. 10: "In a sharp design, A is fully determined by D"
--   - encoding: bounded solution h₊ (h₋) of Assumption 5 → a measurable h bounded for t ∈ (0, ε) (resp. (−ε, 0)), the equation holding almost surely under the law of U given D = d; reason: measurability is needed for the integrals; the bound and the almost-sure quantifier are those of Assumption 5
--   - reading: Assumptions 1-5 without a design restriction → the sharp design (Definition 1) is assumed; reason: p. 20: Sections 4-5 focus on the sharp design (the numerator of Theorem 1); in a fuzzy design τ̂_pdd estimates the numerator only
--   - reading: equation (1) "holds almost surely" → the bridges of Assumption 5 satisfy h_±(d − d*, W) = g_±(d − d*) + Wᵀγ_± almost surely given D = d, for d ∈ D_±(ε); reason: the bridges are partially linear in W on each side
--   - reading: sampling scheme not stated → (D_i, Y_i, W_i, Z_i, A_i), i ∈ ℕ, are independent measurable copies with the design law; the estimator at n uses the first n; reason: the proofs use i.i.d. Chebyshev bounds and a Lyapunov CLT (Hahn et al. 2001; pp. 55, 66-69)
--   - encoding: →p, o_p(1) for vectors and matrices → convergence in probability with outer probabilities, coordinatewise (entrywise); reason: equivalent to convergence in any norm in finite dimension; no measurability of estimators presupposed
--   - encoding: conditional means E[· | D = d] and their one-sided limits at d* used as defined quantities → hypotheses that Y, W_j, Z_j, Z_jW_k, Z_jY are integrable given D = d ∈ D(ε) and that the one-sided limits used (f_{d,±}(d*), means, Cov limits) exist; reason: the paper uses these objects as defined; the hypotheses only exclude undefined cases
--   - encoding: Assumption 8 (kernel symmetric, bounded, continuous at 0, bounded support) → the same, plus K measurable; reason: the kernel constants γ_{k,j} are integrals of K; a non-measurable K makes them undefined
--   - encoding: bandwidth h_n → h_n > 0 for every n; reason: a bandwidth is positive; only undefined cases excluded
--   - correction: W ⫫ (D, Z) | U only for d ∈ D(ε) (Lemma 1b), cutoff excluded → added premise: P(W | D = d*, U = u) = P(W | D = d, U = u) for every d ∈ D(ε) and almost every u given D = d*; reason: step 1 of the proof of Theorem 1 (p. 38) applies W ⫫ D | U at d′ = d*; without it the law of W at the single point d* is unconstrained, and changing only the law of W given D = d* changes the right side of Theorem 1 but not τ₀
--   - correction: invertibility of the limit matrices presupposed (inverses in the statement) → added premise: Γ_{±,1} and Ψ_{±,1} invertible; reason: Lean inverts singular matrices to 0; if a limit matrix is singular (degenerate kernel, f_{d,±}(d*) = 0, or a weak proxy with singular lim Cov(Z, Wᵀ | D), p. 24) the estimators do not converge to the stated limits; in particular Γ_{±,1} invertible forces f_{d,±}(d*) > 0, which excludes the vanishing-density counterexample f_d(d* + t) = c|t|^{100}, h_n = n^{-1/2} to the printed corollary (DISPROOF.md §4); Assumptions 7b-c are therefore not added
--   - correction: Assumption 7 bounds the conditional means and the moments of the residuals ε_y, ε_{w_j}, Z_jε_y, but gives no tail condition on Z_j or Z_jW_k (and, without 7d, none on Y, W_j, Z_jY) → added premise DesignUI: the conditional laws of Y, W_j, Z_j, Z_jW_k and Z_jY given D = d are uniformly integrable for d ∈ D(ε); reason: the proofs control the kernel averages through these moments (Chebyshev, p. 55; "boundedness ... from Assumption 7", pp. 56, 85). Without a tail bound the printed result fails: with Z_jW_k = |t|^{-4} on an event of probability |t|^4 at D = d* + t (mean bounded and continuous, Z_jε_y = 0 there, Assumptions 1-5, 7, 8 and equation (1) intact) and h_n = c n^{-1/5}, a Poisson number of O(1) jumps enters n⁻¹Σω_{i,+}Z_iW_iᵀ, so the design matrices do not converge in probability (DISPROOF.md §7)
--   - correction: E[Wᵀ | D = d*] used interchangeably with the right limit β^w_{+,0} = lim_{ε↓0} E[W | D = d* + ε] (equation (3), p. 22; proof of Corollary 1, step 1, p. 52) → added premise: each W_j is integrable given D = d* and E[W_j | D = d*] = lim_{ε↓0} E[W_j | D = d* + ε]; reason: the model specifies the conditional laws pointwise, and the law at the single point d* is invisible to the sample (D has a Lebesgue density), while τ₀ is an expectation given D = d*; without this link τ₀ can be changed without changing the sampling law. With equation (1) and Theorem 1 the link gives τ₀ = g₊(0) − g₋(0) + (β^w_{+,0})ᵀ(γ₊ − γ₋), the quantity the estimator targets
--
--   **Formalization Note.** This statement supersedes `PlaceboDiscontinuity.corollary_1`, which lacked the premise $E[W_j\mid D=d^*]=\lim_{\epsilon\downarrow0}E[W_j\mid D=d^*+\epsilon]$ and was disproved by two models that differ only in the law of $U$ given $D=d^*$: they have the same sampling law but different $\tau_0$. Nothing else is changed.
-- source:
--   arXiv:2507.12693v2, Corollary 1, p. 28

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

/-- Corollary 1 (consistency, p. 28; corrected: invertible limit matrices and uniformly
integrable design moments added). Let Assumptions 1, 2, 3, 4, 5, 7a and 8 hold in the sharp design
(Section 4-5 standing assumption), with bridges satisfying equation (1) almost surely, the placebo
outcome's law given `U` at the cutoff equal to that on `D(ε)`, invertible `Γ_{±,1}`, `Ψ_{±,1}`, and
uniformly integrable conditional laws of `Y`, `W_j`, `Z_j`, `Z_jW_k`, `Z_jY` given `D = d` on
`D(ε)` (DISPROOF.md §4, §5, §7). If `nh_n → ∞` and `h_n → 0` then `τ̂_pdd →p τ₀`.

**Formalization Note.** `hcut`: each `W_j` is integrable given `D = d*`, and
`E[W_j | D = d*] = lim_{ε↓0} E[W_j | D = d* + ε]`. The paper uses this identification when it
replaces `E[Wᵀ | D = d*]` by the right limit `β^w_{+,0}` (equation (3), p. 22; proof of
Corollary 1, step 1, p. 52). It is the only difference from the superseded
`PlaceboDiscontinuity.corollary_1`: there the law of `U` given `D = d*` (on which `τ₀` depends) was tied
to the neighbouring laws only by mutual absolute continuity, so `τ₀` was not determined by the
sampling law. -/
theorem corollary_1_v2 {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (hX : IsIIDSample P X O) (hgen : Generates M O) (ε : ℝ) (hε : 0 < ε) (Zε : Set (Vec q))
    (hZ : M.IsPlaceboSupport ε Zε) (h1 : M.Assumption1) (h2 : M.Assumption2 ε Zε)
    (h3 : M.Assumption3 ε) (h4 : M.Assumption4 ε) (hp hm : ℝ → Vec q → ℝ)
    (hbp : M.IsBridgePlus ε hp) (hbm : M.IsBridgeMinus ε hm) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (heq1 : Eq1AS M ε hp hm g γ) (hsharp : M.IsSharp ε)
    (hW : M.PlaceboOutcomeAtCutoff ε) (h7a : O.Assumption7a ε g)
    (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Tendsto hn atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε)
    (hlim : O.MeanLimits)
    (hcut : ∀ j : Fin q, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.1 j) (O.obs O.dstar) ∧
      Tendsto (O.muW j) (𝓝[>] 0) (𝓝 (O.muW j 0)))
    (hinv : ∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det) :
    ConvInProb P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).tauHatPdd (path X ω) n)
      M.tau0 := by sorry

end PlaceboDiscontinuity
