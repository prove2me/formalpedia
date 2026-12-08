-- Prove2me | Theorems.hex_f1.hex_8d.Thm_TeleMetrology_theorem_2
-- name    : TeleMetrology.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:59.109681+00:00
-- url     : https://prove2.me/theorems/f18d1d23-54cd-55f2-8518-ac7894dcc0ff
-- title:
--   Theorem 2 (No-go: tele-covariance implies SQL), Eq. (7): $\bar I^n_\theta=nB(\rho_{\mathcal E_\theta})$ (corrected: joint covariance; QCRB regularity; (R); finite-energy channels in (c′))
-- statement:
--   **(I) Finite dimension.** Let $d\ge1$, $n\ge1$, $\Theta\subseteq\mathbb R$, and let $(\mathcal E_\theta)_{\theta\in\Theta}$ be jointly teleportation-covariant channels $\mathbb C^d\to\mathbb C^{d'}$; let $\theta\in\Theta$ and $B(\rho_{\mathcal E_\theta})=\limsup_{\theta'\to\theta}8[1-F(\rho_{\mathcal E_\theta},\rho_{\mathcal E_{\theta'}})]/(\theta'-\theta)^2$ (Choi QFI, root fidelity).
--   (a) The adaptive QFI is $\bar I^n_\theta=n\,B(\rho_{\mathcal E_\theta})$.
--   (b) QCRB: if $\theta$ is an accumulation point of $\Theta$, then for every valid protocol and every real-valued measurement of its output giving an estimate that is locally unbiased at $\theta$ with second moment continuous at $\theta$, $\mathrm{Var}(\theta)\ge1/\bar I^n_\theta$ (with $1/\infty=0$).
--   (c) Attainment: the non-adaptive protocol sending $n$ maximally entangled probes is valid and has output $\rho_{\mathcal E_\theta}^{\otimes n}$ for every $\theta\in\Theta$; the QFI of $\theta\mapsto\rho_{\mathcal E_\theta}^{\otimes n}$ equals $\bar I^n_\theta$; and if the Choi family is $C^2$ with constant rank near $\theta$ (premise (R)) and $B(\rho_{\mathcal E_\theta})\ne0$, some real-valued measurement of $\rho_{\mathcal E_\theta}^{\otimes n}$ gives a locally unbiased estimate (second moment continuous at $\theta$) with variance exactly $1/(nB(\rho_{\mathcal E_\theta}))$.
--
--   **(II) Bosonic.** Let $n\ge1$ and $(\mathcal E_\theta)_{\theta\in\Theta}$ jointly displacement-covariant channels from $m$ to $m'$ modes, $\theta\in\Theta$, and suppose that for every $\theta'\in\Theta$ the limit $G(\theta')=\lim_{\mu\to\infty}F(\rho^\mu_{\mathcal E_\theta},\rho^\mu_{\mathcal E_{\theta'}})$ exists.
--   (a′) $\bar I^n_\theta=n\limsup_{\theta'\to\theta}8[1-G(\theta')]/(\theta'-\theta)^2$, where $\bar I^n_\theta$ is the supremum over valid energy-bounded protocols.
--   (b′) The QCRB of (b) holds for every valid energy-bounded protocol.
--   (c′) The QFI of $\theta\mapsto\rho^{\mu\,\otimes n}_{\mathcal E_\theta}$ tends to $\bar I^n_\theta$ as $\mu\to\infty$, and, if every $\mathcal E_\theta$ maps states of finite mean photon number to states of finite mean photon number, for every $\mu>1/2$ the protocol sending $n$ TMSV states $\Phi^\mu$ is valid, energy-bounded, with output $\rho^{\mu\,\otimes n}_{\mathcal E_\theta}$.
--
--   Differences from the source:
--   - correction: E_θ teleportation-covariant: for each teleportation unitary U some unitary V with E_θ(UρU†) = V E_θ(ρ) V† (Eq. (2), p. 2), V allowed to depend on θ → jointly teleportation-covariant: for each U one V for every parameter value (IsJointlyTeleCovariant; IsJointlyDispCovariant for bosonic channels); reason: evidence: Lemma 1's Λ̄ is θ-independent (PDF 2), built from the teleportation LOCC with Bob's corrections V_k (Fig. 2-3 captions, PDF 3, 7), which is θ-independent only if V_k is; footnote [62] excludes loss parameters, whose corrections depend on η. Counterexample to the printed statement: E_θ(ρ) = e^{-iθZ/2} ρ e^{iθZ/2} is covariant at each θ with B(ρ_{E_θ}) = 1, but n sequential uses on |+⟩ give QFI n² > n for n ≥ 2. Excluded cases: families whose correction unitaries depend on the parameter (e.g. unitary or loss-parameter families); every family the paper treats satisfies the premise
--   - reading: 8[1 − F(ρ_θ, ρ_{θ+dθ})]/dθ² with infinitesimal dθ (Eqs. (1), (7)) → limsup of 8(1 − F(ρ_θ, ρ_θ'))/(θ' − θ)² as θ' → θ inside Θ \ {θ}, valued in [0, ∞] (qfiOf); reason: the paper's expression whenever the limit exists; the limsup needs no differentiability and makes the identities exact
--   - encoding: Var(θ) ≥ 1/Ī^n_θ for the estimate obtained by measuring the output (p. 2) → a real-valued measurement is an affine map from states to Borel probability measures on ℝ (a POVM on ℝ); the bound is written (Ī^n_θ)⁻¹ ≤ Var in [0, ∞] with 1/∞ = 0; θ must be an accumulation point of Θ; reason: Lean convention; at an isolated point of Θ no derivative of the mean is defined, and with Ī = ∞ the product form Ī·Var ≥ 1 would fail at Var = 0
--   - correction: QCRB quoted from [1, 2] for an unbiased estimator, without regularity conditions → the estimator is locally unbiased at θ (finite second moments near θ, mean θ at θ, derivative of the mean 1) and its second moment is continuous at θ; reason: standard regularity of the Cramér-Rao bound (the paper quotes the QCRB [1, 2] and notes discontinuities of fidelity and QFI at border points, PDF 19); the continuity premise controls the variance at θ + dθ in the fidelity form of the bound. Excluded cases: estimators whose second moment jumps at θ
--   - correction: 'For large n, the QCRB is achievable by entanglement-based non-adaptive protocols' (Gill-Massar [S5], no conditions) → under premise (R) (Choi matrix C² with constant rank on an open interval around θ inside Θ) and B(ρ_{E_θ}) ≠ 0, a measurement of ρ_{E_θ}^{⊗n} gives a locally unbiased estimate with variance exactly 1/(n B); reason: at rank-changing points the fidelity QFI and the SLD QFI differ (PDF 19, [S11, S18]) and exact attainment needs the SLD; B = 0 means no locally unbiased estimator exists. Counterexample without (R): the Pauli family with probabilities (1 − θ², θ², 0, 0) is jointly covariant and its Choi rank drops at θ = 0, where B = 4, but every output depends on θ only through θ², so the mean of any estimate has derivative 0 at θ = 0 and no locally unbiased estimate exists. Excluded cases: rank-changing points and points with B = 0
--   - generalization: the QCRB is achievable for large n → attained exactly for every n ≥ 1 by a measurement on ρ_{E_θ}^{⊗n}; reason: exact attainment for every n implies achievability for large n
--   - encoding: adaptive protocol P = {Λ_0, …, Λ_n} with dynamic registers a, b (Fig. 1, Eq. (25)); outputs averaged over measurement outcomes → Protocol d d' n: arbitrary finite register types per round, initial state ρ0 of register plus first probe, CPTP maps Λ i, final CPTP map Λfin to an arbitrary finite output; Λ_n = Λfin ∘ Λ (n−1); reason: Lean convention; every protocol of the paper is one of these and conversely
--   - generalization: bosonic adaptive protocols with registers bounded in energy by N(n) for any θ and µ (PDF 8), and Ī^n_θ including the energy-unbounded asymptotic protocols (PDF 11) → BProtocol with registers made of a finite-dimensional system and finitely many modes, channels given by Kraus operators; EnergyBounded bounds, for each parameter value t, the mean photon number of every state fed into a probing by a finite N(t); Ī^n_θ = sup over valid energy-bounded protocols (each TMSV protocol of a finite-energy family is one); reason: the paper's class is contained in this one, so the variance bounds for every energy-bounded protocol generalize the paper's; the proof, Eqs. (27)-(33), (44), compares states only at the parameter values involved; a bound uniform over an unbounded parameter set would exclude the TMSV protocols themselves (for w ∈ (0, ∞) the register energy after one probing grows with w), whose limit performance the paper includes in Ī^n_θ; with the per-parameter bound they belong to the class and the supremum is the paper's
--   - correction: 'Since these are physical states, it is always possible to find such a common bound' (PDF 8), for every teleportation-covariant bosonic channel → hypothesis on the TMSV-protocol part of (c′): every E_θ maps density operators of finite mean photon number to ones of finite mean photon number (PreservesFiniteEnergy); reason: a displacement-covariant channel can have infinite-energy outputs (a random-displacement channel ρ ↦ ∫ p(ξ) D(ξ)ρD(ξ)† dξ with a heavy-tailed p of infinite second moment), and then the register of the TMSV protocol has infinite energy after the first probing, contrary to the paper's assertion; the paper's physical channels (Gaussian, random displacements with finite moments) satisfy the premise. Excluded cases: channels with infinite-energy outputs, only in this sub-clause
--   - reading: for bosonic channels F(ρ_{E_θ}, ρ_{E_θ+dθ}) := lim_µ F(ρ^µ_{E_θ}, ρ^µ_{E_θ+dθ}) ('we implicitly assume') → hypothesis: for every θ' ∈ Θ the limit G θ' = lim_{µ→∞} F(ρ^µ_{E_θ}, ρ^µ_{E_θ'}) exists; Ī^n_θ = n · qfiOf Θ θ G (µ-limit inside, dθ → 0 outside, the order of the display (7)); reason: the paper states the existence of the µ-limit as an implicit assumption; the order of limits is the display's (the proof's Eqs. (52)-(53) take dθ → 0 first and assert the two agree)
--   - encoding: qudit dimension d (implicitly ≥ 1) → hypothesis 0 < d; reason: at d = 0 there is no state, the protocol class is empty and the infimum or supremum takes a junk value
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Theorem 2, p. 2

import Mathlib
import Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite
import Definitions.hex_a3.hex_2a.Def_TeleMetrology_Bosonic

open Filter Topology MeasureTheory
open scoped ENNReal

namespace TeleMetrology

/-- **Theorem 2 (No-go: tele-covariance implies SQL)**, Eq. (7), p. 2 (arXiv:1609.02160v3),
with the joint teleportation-covariance correction.

(I) *Finite dimension.* Let `E θ` (`θ ∈ Θ ⊆ ℝ`) be jointly teleportation-covariant channels
`ℂ^d → ℂ^{d'}` (`d ≥ 1`), `n ≥ 1` and `θ ∈ Θ`.
(a) The adaptive QFI is `Ī^n_θ = n B(ρ_{E_θ})`, `B` the fidelity-form QFI of the Choi matrices.
(b) QCRB: if `θ` is an accumulation point of `Θ`, every real-valued measurement of the output of
any valid protocol that gives a locally unbiased estimate at `θ`, with second moment continuous
at `θ`, has `Var(θ) ≥ 1/Ī^n_θ` (`1/∞ = 0`).
(c) Attainment: the non-adaptive protocol sending `n` maximally entangled probes is a valid
protocol with output `ρ_{E_θ}^{⊗n}`, whose QFI equals `Ī^n_θ`; and under the regularity premise
(R) (`C²`, constant-rank Choi family near `θ`) with `B(ρ_{E_θ}) ≠ 0`, some measurement of
`ρ_{E_θ}^{⊗n}` gives a locally unbiased estimate with variance exactly `1/(n B(ρ_{E_θ}))`.

(II) *Bosonic.* Let `E θ` be jointly displacement-covariant channels from `m` to `m'` modes,
`n ≥ 1`, `θ ∈ Θ`, and assume (as the paper does) that the limits
`G θ' = lim_µ F(ρ^µ_{E_θ}, ρ^µ_{E_{θ'}})` exist.
(a') `Ī^n_θ = n · limsup_{θ'→θ} 8[1 − G θ']/(θ' − θ)²` (`Ī^n_θ` over energy-bounded protocols).
(b') The QCRB of (b) for every valid energy-bounded protocol.
(c') The QFI of `ρ^{µ ⊗ n}_{E_θ}` tends to `Ī^n_θ` as `µ → ∞`, and, when the channels map
finite-energy states to finite-energy states, for every `µ > 1/2` the TMSV protocol (output
`ρ^{µ ⊗ n}_{E_θ}`) is a valid energy-bounded protocol. -/
theorem theorem_2 :
    (∀ (d d' n : ℕ) (Θ : Set ℝ) (E : ℝ → Chan (Fin d) (Fin d')) (θ : ℝ),
      0 < d → 1 ≤ n → (∀ t ∈ Θ, IsCPTP (E t)) → IsJointlyTeleCovariant (fun t : Θ => E t) →
      θ ∈ Θ →
      adaptiveQFI Θ E n θ = n * choiQFI Θ E θ ∧
      ((𝓝[Θ \ {θ}] θ).NeBot →
        ∀ P : Protocol d d' n, P.IsValid →
        ∀ law : Matrix P.Out P.Out ℂ → Measure ℝ, IsRealMeasurementOn IsDensity law →
          IsLocallyUnbiased Θ law (fun t => P.output (E t)) θ →
          SecondMomentContinuous Θ law (fun t => P.output (E t)) θ →
          (adaptiveQFI Θ E n θ)⁻¹ ≤ ENNReal.ofReal (estVar law (fun t => P.output (E t)) θ)) ∧
      (∃ P : Protocol d d' n, P.IsValid ∧ ∃ e : P.Out ≃ (Fin n → Fin d × Fin d'),
        ∀ t ∈ Θ, P.output (E t) = (tensorPow (choi (E t)) n).submatrix e e) ∧
      qfi Θ (fun t => tensorPow (choi (E t)) n) θ = adaptiveQFI Θ E n θ ∧
      (ChoiRegular Θ E θ → choiQFI Θ E θ ≠ 0 →
        ∃ law : Matrix (Fin n → Fin d × Fin d') (Fin n → Fin d × Fin d') ℂ → Measure ℝ,
          IsRealMeasurementOn IsDensity law ∧
          IsLocallyUnbiased Θ law (fun t => tensorPow (choi (E t)) n) θ ∧
          SecondMomentContinuous Θ law (fun t => tensorPow (choi (E t)) n) θ ∧
          ENNReal.ofReal (estVar law (fun t => tensorPow (choi (E t)) n) θ) =
            ((n : ℝ≥0∞) * choiQFI Θ E θ)⁻¹)) ∧
    (∀ (m m' n : ℕ) (Θ : Set ℝ) (E : ℝ → ℕ → Matrix (Fock m') (Fock m) ℂ) (θ : ℝ)
      (G : ℝ → ℝ),
      1 ≤ n → (∀ t ∈ Θ, IsKraus (E t)) → IsJointlyDispCovariant (fun t : Θ => E t) → θ ∈ Θ →
      (∀ t ∈ Θ, Tendsto (fun mu => fidOp (choiMu mu (E θ)) (choiMu mu (E t))) atTop (𝓝 (G t))) →
      bAdaptiveQFI Θ E n θ = n * qfiOf Θ θ G ∧
      ((𝓝[Θ \ {θ}] θ).NeBot →
        ∀ P : BProtocol m m' n, P.IsValid → P.EnergyBounded (fun t : Θ => E t) →
        ∀ law : Matrix (Reg P.kOut P.MOut) (Reg P.kOut P.MOut) ℂ → Measure ℝ,
          IsRealMeasurementOn IsDensityOp law →
          IsLocallyUnbiased Θ law (fun t => P.output (E t)) θ →
          SecondMomentContinuous Θ law (fun t => P.output (E t)) θ →
          (bAdaptiveQFI Θ E n θ)⁻¹ ≤ ENNReal.ofReal (estVar law (fun t => P.output (E t)) θ)) ∧
      Tendsto (fun mu => bqfi Θ (fun t => tensorPow (choiMu mu (E t)) n) θ) atTop
        (𝓝 (bAdaptiveQFI Θ E n θ)) ∧
      ((∀ t ∈ Θ, PreservesFiniteEnergy (E t)) → ∀ mu : ℝ, 1 / 2 < mu →
        ∃ P : BProtocol m m' n, P.IsValid ∧ P.EnergyBounded (fun t : Θ => E t) ∧
          ∃ e : Reg P.kOut P.MOut ≃ (Fin n → Fock m × Fock m'),
            ∀ t ∈ Θ, P.output (E t) = (tensorPow (choiMu mu (E t)) n).submatrix e e)) := by sorry

end TeleMetrology
