-- Prove2me | Theorems.hex_ed.hex_f5.Thm_QChernoffMetric_eq_71_72
-- name    : QChernoffMetric.eq_71_72
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:12.191114+00:00
-- url     : https://prove2.me/theorems/edf5e1bf-f42f-540e-95cc-f69a5856418b
-- title:
--   Eqs. (71)-(72) — local metric: $\tfrac12$ Bures on strictly mixed states, Fubini–Study on pure states, discontinuous at the pure states
-- statement:
--   (a) (Eq. (71)) For a full-rank density matrix $\rho=U\mathrm{diag}(\lambda)U^\dagger$ and Hermitian traceless $d\rho$, $D_{CC}(\rho,\rho-t\,d\rho)=t^2\,ds^2_{CC}+o(t^2)$ with $ds^2_{CC}=\tfrac12 ds^2_{BU}$, $ds^2_{BU}=\tfrac12\sum_{ij}|\langle i|d\rho|j\rangle|^2/(\lambda_i+\lambda_j)$ (Eq. (69)), and $1-F(\rho,\rho-t\,d\rho)=t^2ds^2_{BU}+o(t^2)$.
--   (b) (Eq. (72)) For pure states $|\psi\rangle\langle\psi|$, $|\varphi\rangle\langle\varphi|$: $F=|\langle\psi|\varphi\rangle|^2$ and $D_{CC}=-\log F$ ($+\infty$ if orthogonal). Along every $C^2$ curve $\gamma$ of unit vectors with $\gamma(0)=\psi$, $D_{CC}$ and $1-F$ both equal $t^2(\|\gamma'(0)\|^2-|\langle\psi,\gamma'(0)\rangle|^2)+o(t^2)$: $ds^2_{CC}=1-F=ds^2_{BU}$, the Fubini–Study metric.
--   (c) For $d\ge2$, as the spectrum of $\rho_n=U\mathrm{diag}(\lambda^{(n)})U^\dagger$ tends to $(1,0,\dots,0)$ ($\psi$ the first column of $U$), the mixed-state coefficient of (a) in the unitary direction $d\rho_n=i[H,\rho_n]$ tends to one half of the pure-state coefficient $\|H\psi\|^2-|\langle\psi,H\psi\rangle|^2$ of (b) for $\gamma(t)=e^{-itH}\psi$: $ds^2_{CC}$ is discontinuous at the pure states.
--
--   Differences from the source:
--   - reading: neighbouring (strictly mixed) density matrices ρ, ρ − dρ, dρ Hermitian traceless → ρ positive definite with trace 1, X Hermitian with trace 0; reason: the derivation uses (41)-(43) "for a > 0" and the series (43) for a > b, (68) needs 0 < p(b) < 1 ("strictly mixed states"); singular ρ is treated separately (pure states)
--   - encoding: ds² = D(ρ, ρ − dρ) to order dρ² ("+ higher order terms", Eqs. (39)-(40)) → Tendsto (D(ρ, ρ − t·dρ))/t² as t → 0, t ≠ 0, for each fixed direction dρ; reason: the metric is by definition the second-order coefficient along a fixed direction; same quantity
--   - encoding: min over s ∈ [0,1] → infimum ⨅ s ∈ [0,1] (Qchern, classicalQ); matrix powers by the Hermitian functional calculus with 0⁰ = 1; reason: footnote 3 says the min is properly an infimum; the infimum over [0,1] equals that over (0,1) whatever the 0⁰ convention
--   - encoding: D_CC maximizes the exponent over all single-copy generalized measurements {E_b}_{b=1}^M (Eq. (32)) → QCC = infimum over all POVMs with any finite number M of outcomes (Σ M, POVM d M) of the classical coefficient; reason: the definition (32) itself; no restriction on M or to projective measurements
--   - encoding: eigenbasis {|i⟩} of ρ = Σ λ_i|i⟩⟨i| and matrix elements ⟨i|dρ|j⟩ → any eigendecomposition ρ = U diag(λ) U† with U unitary, ⟨i|dρ|j⟩ = (U† dρ U)_ij; reason: covers every choice of eigenbasis (the formula is basis independent for repeated eigenvalues)
--   - encoding: D_QC = −log Q, D_CC = −log QCC (Eqs. (27), (32)) → −Real.log of the coefficient inside the second-order limits; EReal-valued negLogE (+∞ at 0) elsewhere; reason: near t = 0 the coefficient tends to 1 > 0, so Real.log is evaluated at positive arguments; negLogE gives +∞ for orthogonal supports as the paper does
--   - reading: pure states, "ρ − dρ is also a pure state (ρ − dρ = UρU†)" → C² curves γ of unit vectors with γ(0) = ψ, Fubini–Study coefficient ‖γ′(0)‖² − |⟨ψ, γ′(0)⟩|²; reason: variations of a pure state within the pure states are exactly such curves; the FS line element of a unit-vector curve
--   - generalization: "ds²_CC shows a discontinuity when the mixed state ρ approaches the set of pure states" → the limit of the mixed-state coefficient along unitary directions i[H, ρₙ] equals one half of the pure-state Fubini–Study coefficient; reason: the factor 1/2 is the one the paper computes for qubits ((74)-(75), "a factor 2 larger"); stating it implies the printed discontinuity whenever the pure value is nonzero
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eqs. (71)-(72), p. 11

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

open Matrix Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eqs. (71)-(72)** — the local metric `ds²_CC` (arXiv:0708.2343v2, p. 11).

(a) *Strictly mixed states, Eq. (71).* For a full-rank density matrix `ρ = U diag(λ) U†` and a
Hermitian traceless `dρ` with `Y = U† dρ U`: `D_CC(ρ, ρ − t dρ) = t² · ½ ds²_BU + o(t²)` with
`ds²_BU = ½ Σᵢⱼ |Yᵢⱼ|²/(λᵢ + λⱼ)` (Eq. (69)), and `1 − F(ρ, ρ − t dρ) = t² ds²_BU + o(t²)`.

(b) *Pure states, Eq. (72).* For unit vectors `ψ, φ`: `D_CC(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = −log F =
−log |⟨ψ, φ⟩|²` (`+∞` if orthogonal). For every `C²` curve `γ` of unit vectors with `γ(0) = ψ`,
both `D_CC(|ψ⟩⟨ψ|, |γ(t)⟩⟨γ(t)|)` and `1 − F(|ψ⟩⟨ψ|, |γ(t)⟩⟨γ(t)|)` equal
`t² (‖γ′(0)‖² − |⟨ψ, γ′(0)⟩|²) + o(t²)`: `ds²_CC = 1 − F = ds²_BU`, the Fubini–Study metric.

(c) *Discontinuity.* Let `d ≥ 2`, `U` unitary with first column `ψ`, `H` Hermitian, and let
`λ⁽ⁿ⁾` be strictly positive spectra summing to `1` with `λ⁽ⁿ⁾ → (1, 0, …, 0)`. For
`ρₙ = U diag(λ⁽ⁿ⁾) U†` and the unitary direction `dρₙ = i[H, ρₙ]` (so `ρₙ − t dρₙ ≈ e^{−itH}ρₙe^{itH}`),
the mixed-state coefficient `½ ds²_BU(ρₙ; dρₙ)` of (a) tends to **one half** of the pure-state
coefficient `‖Hψ‖² − |⟨ψ, Hψ⟩|²` of (b) for the curve `γ(t) = e^{−itH}ψ`. -/
theorem eq_71_72 {d : ℕ} :
    (∀ (ρ : Mat d), ρ.PosDef → ρ.trace = 1 → ∀ (X : Mat d), X.IsHermitian → X.trace = 0 →
      ∀ (U : Mat d) (lam : Fin d → ℝ), IsEigendecomp ρ U lam →
        Tendsto (fun t : ℝ => -Real.log (QCC ρ (ρ - (t : ℂ) • X)) / t ^ 2) (𝓝[≠] 0)
            (𝓝 ((1 / 2 : ℝ) * buresForm lam (Uᴴ * X * U))) ∧
          Tendsto (fun t : ℝ => (1 - fid ρ (ρ - (t : ℂ) • X)) / t ^ 2) (𝓝[≠] 0)
            (𝓝 (buresForm lam (Uᴴ * X * U)))) ∧
    (∀ (ψ φ : Fin d → ℂ), vnorm2 ψ = 1 → vnorm2 φ = 1 →
      DCC (pureState ψ) (pureState φ) = negLogE (‖vinner ψ φ‖ ^ 2) ∧
        fid (pureState ψ) (pureState φ) = ‖vinner ψ φ‖ ^ 2) ∧
    (∀ (ψ : Fin d → ℂ) (γ : ℝ → Fin d → ℂ), vnorm2 ψ = 1 → ContDiff ℝ 2 γ →
      (∀ t, vnorm2 (γ t) = 1) → γ 0 = ψ →
        Tendsto (fun t : ℝ => -Real.log (QCC (pureState ψ) (pureState (γ t))) / t ^ 2) (𝓝[≠] 0)
            (𝓝 (vnorm2 (deriv γ 0) - ‖vinner ψ (deriv γ 0)‖ ^ 2)) ∧
          Tendsto (fun t : ℝ => (1 - fid (pureState ψ) (pureState (γ t))) / t ^ 2) (𝓝[≠] 0)
            (𝓝 (vnorm2 (deriv γ 0) - ‖vinner ψ (deriv γ 0)‖ ^ 2))) ∧
    (∀ (hd : 2 ≤ d) (U : Mat d) (H : Mat d) (lamSeq : ℕ → Fin d → ℝ),
      U ∈ unitaryGroup (Fin d) ℂ → H.IsHermitian →
      (∀ n i, 0 < lamSeq n i) → (∀ n, ∑ i, lamSeq n i = 1) →
      Tendsto lamSeq atTop (𝓝 (Pi.single ⟨0, by omega⟩ 1)) →
        let ψ : Fin d → ℂ := fun i => U i ⟨0, by omega⟩
        let ρn : ℕ → Mat d := fun n => U * diagR (lamSeq n) * Uᴴ
        let Xn : ℕ → Mat d := fun n => Complex.I • (H * ρn n - ρn n * H)
        Tendsto (fun n => (1 / 2 : ℝ) * buresForm (lamSeq n) (Uᴴ * Xn n * U)) atTop
          (𝓝 ((1 / 2 : ℝ) * (vnorm2 (H *ᵥ ψ) - ‖vinner ψ (H *ᵥ ψ)‖ ^ 2)))) := by sorry

end QChernoffMetric
