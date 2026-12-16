-- Prove2me | Theorems.hex_e7.hex_08.Thm_MayersUSQC_theorem_1
-- name    : MayersUSQC.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:19.315202+00:00
-- url     : https://prove2.me/theorems/e7081e39-a8d4-5afb-ae61-90eb54deb515
-- title:
--   Theorem 1 — the BB84 variant is $f$-private, $f=\sigma/\ln2+m^{\max}\xi$, against every attack
-- statement:
--   Let $\delta>0$ be the tolerated error rate, $0<p_T\le1$ the probability that a position is tested, $p_E=1-p_T$, $\varepsilon>0$ and $\tau>0$ the parameters of $\mathcal X'_2$, and $n_E^{\min},n_\Omega^{\min},m^{\max}$ the bounds of $\mathcal X_3$. Let
--   $$\mu=\exp\Big(\frac{-\varepsilon^2\min\{p_T^2,p_E^2\}}{2\delta+\varepsilon}n_\Omega^{\min}+\frac{2\varepsilon^2p_E^2}{(2\delta+\varepsilon)^2}\Big),$$
--   $\gamma=\mu^{1/2}$, $\eta=2\sqrt\gamma+\gamma$, $\lambda=2^{-\tau n_E^{\min}}$, $\xi=\gamma+\lambda+\eta+2\sqrt{2\eta}$ and $\sigma=\eta+\sqrt{2\eta}$. Then the protocol of Section 4 with validation $\mathcal P=\mathcal P_T\wedge\mathcal X_1\wedge\mathcal X'_2\wedge\mathcal X_3$ is $f$-private with $f=\sigma/\ln2+m^{\max}\xi$: for every number $N$ of photons, every rule choosing $F$ and $m$ from the public data, every strategy of Eve (finite ancilla, transmission isometry, final POVM chosen in view of all announcements) and every Bob detector satisfying the detector assumption,
--   $$\sum_mp(m)\,(m-H_m(k|v))\le\frac{\sigma}{\ln2}+m^{\max}\xi .$$
--
--   Differences from the source:
--   - encoding: The protocol if f-private → the protocol is f-private; reason: typo
--   - reading: p_T > 0, the probability that a position is tested → 0 < p_T ≤ 1; reason: p_T is a probability
--   - reading: 𝒳′₂: H^{−1}(1 − (r + m)/n_E − τ) n_E ≥ 2d_+(ε) → n_E > 0, 0 ≤ 1 − (r + m)/n_E − τ, and H^{−1}(1 − (r + m)/n_E − τ) n_E ≥ 2d_+(ε); reason: H^{−1} is defined on [0, 1] only and (r + m)/n_E is undefined for n_E = 0; a run outside this domain fails the constraint
--   - generalization: 𝒳₁: d′ ≥ d_+(β), d′ the number of errors the code corrects, β > 0 → an arbitrary predicate 𝒳₁ of the public data; reason: f does not involve β or d′, and the paper's 𝒳₁ is such a predicate
--   - generalization: r and m depend on d_T; F and K are determined in view of n_E, r and m (pp. 368–370) → F, r and m are arbitrary functions (a CodeRule) of the public data (a, b, R, g[R], 𝒟, h[R]) available before Step 5; reason: every rule of the paper is such a function; the statement holds for all of them
--   - reading: quantum systems H^A, H^B, H^E (Section 3.3 works with a finite orthonormal basis) → finite-dimensional spaces ℂ^bS, ℂ^e and finite outcome sets J; reason: the paper's preliminaries (p. 362) define the partial trace through a finite basis
--   - encoding: any realization of the BB84 states (Fig. 1: 0°, 90°, 45°, −45°) → |0⟩, |1⟩, (|0⟩ ± |1⟩)/√2; reason: the paper says the proof is the same for any realization; this is the one of Fig. 1
--   - reading: Step 2: "If Bob detects a photon at position i, the associated outcome is denoted ⊥" → 𝒟 = {i | h[i] ≠ ⊥} is the set of detected positions; reason: the definition of 𝒟 on p. 368 and its use throughout
--   - encoding: Eve's unitary U on H^A ⊗ H^B ⊗ H^E with her ancilla, after which Bob gets H^B and Eve keeps H^E and H^A (p. 375) → an isometry V : H^A → H^B ⊗ H^E (H^E may contain a copy of H^A) and a POVM on H^E indexed by all public data; reason: every unitary with a fixed ancilla state gives such an isometry and every isometry arises so
--   - encoding: detector assumption: for every state of H^B the distribution of (𝒟, h[R]) is the same for b and b̃ (p. 372) → equality of the operators Σ_{h with given (𝒟, h[R])} E^B_{h|b} and the same sum for b̃; reason: p. 376: the two forms are equivalent by linear algebra
--   - encoding: announced substrings g[R], h[R] → strings equal to g (resp. h) on R and ⊥ (none) outside R, together with R; reason: they carry the same information
--   - encoding: the bound for every strategy adopted by Eve (Definition 1) → universal quantification over the finite types bS, e, J, the isometry, Eve's POVM family and Bob's detector; reason: the same quantifiers
--   - generalization: n_E^min, n_Ω^min and m^max are deterministic functions of all the parameters, linear in the security parameter N (p. 371) → arbitrary natural numbers (fields of Params), for every N; reason: the bound is claimed for every value of these parameters; the paper's choices are particular values
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Theorem 1, p. 372

import Mathlib
import Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Theorem 1 (p. 372): let `δ > 0` be the tolerated
error rate and `p_T > 0` the probability that a position is tested (the parameters of `𝒫_T`),
`p_E = 1 − p_T`, `ε > 0` and `τ > 0` the parameters of `𝒳′₂`, and `n_E^min`, `n_Ω^min`, `m^max`
the bounds of `𝒳₃`. Let
`μ = exp(−ε² min{p_T², p_E²} n_Ω^min / (2δ + ε) + 2ε² p_E² / (2δ + ε)²)`, `γ = μ^{1/2}`,
`η = 2√γ + γ`, `λ = 2^{−τ n_E^min}`, `ξ = γ + λ + η + 2√(2η)` and `σ = η + √(2η)`. The protocol of
Section 4, with validation `𝒫 = 𝒫_T ∧ 𝒳₁ ∧ 𝒳′₂ ∧ 𝒳₃`, is `f`-private with
`f = σ/ln 2 + m^max ξ`: for every strategy of Eve (any finite ancilla, any transmission isometry,
any final measurement chosen in view of all public data) and every Bob detector satisfying the
detector assumption (p. 372), `Σ_m p(m)(m − H_m(k|v)) ≤ f`. This holds for every number `N` of
photons, every rule choosing `F` and `m` from the public data and every public predicate `𝒳₁`. -/
theorem theorem_1 (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (hB : IsBobDetector B)
    (hdet : DetectorAssumption B) (S : EveStrategy N rule bS e J) :
    let μ := fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin
    let γ := Real.sqrt μ
    let η := 2 * Real.sqrt γ + γ
    let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
    let ξ := γ + lam + η + 2 * Real.sqrt (2 * η)
    let σ := η + Real.sqrt (2 * η)
    privacySum (origLaw P rule X1 B S false) ≤ σ / Real.log 2 + (P.mmax : ℝ) * ξ := by sorry

end MayersUSQC
