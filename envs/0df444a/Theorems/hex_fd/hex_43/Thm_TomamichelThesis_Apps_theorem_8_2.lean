-- Prove2me | Theorems.hex_fd.hex_43.Thm_TomamichelThesis_Apps_theorem_8_2
-- name    : TomamichelThesis.Apps.theorem_8_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:02.988821+00:00
-- url     : https://prove2.me/theorems/fd43b9bb-0c94-5ded-a062-f0e7c70bfb7f
-- title:
--   Theorem 8.2 (corrected: direct bound for normalized ρ_ZE; Def. 5.2's inner H^ε read as H) — one-shot randomness extraction: H^{ε₁}_min(Z|E) − 2 log(1/ε₂) + 1 ≤ ℓ^ε(Z|E) ≤ H^{√(2ε−ε²)}_min(Z|E)
-- statement:
--   Let $\rho_{ZE}\in\mathcal S_\le(\mathcal H_{ZE})$ be classical on $Z$ and let $0<\varepsilon<1$. Then the maximal number $\ell^\varepsilon(Z|E)_\rho$ of bits of uniform randomness, independent of $E$, extractable by an ε-good protocol satisfies:
--
--   * (direct bound, (8.7)) if $\operatorname{tr}\rho_{ZE}=1$, then $H^{\varepsilon_1}_{\min}(Z|E)_\rho-2\log\frac1{\varepsilon_2}+1\le\ell^\varepsilon(Z|E)_\rho$ for all $\varepsilon_1\ge0$, $\varepsilon_2>0$ with $\varepsilon_1+\varepsilon_2=\varepsilon$;
--   * (converse bound, (8.9)) if $\sqrt{2\varepsilon-\varepsilon^2}<\sqrt{\operatorname{tr}\rho_{ZE}}$, then $\ell^\varepsilon(Z|E)_\rho\le H^{\sqrt{2\varepsilon-\varepsilon^2}}_{\min}(Z|E)_\rho$.
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74) prints H^ε_min(A|B)_ρ := max_ρ̃ H^ε_min(A|B)_ρ̃ and H^ε_max(A|B)_ρ := min_ρ̃ H^ε_max(A|B)_ρ̃ (the smooth entropy inside its own definition) → smoothCondMin ε ρ = sSup (condMin '' ball ρ ε) and smoothCondMax ε ρ = sInf (condMax '' ball ρ ε) (non-smooth H_min, H_max inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says there is ρ̃ ∈ B^ε(ρ_AB) with H^ε_min(A|B)_ρ = H_min(A|B)_ρ̃ and that H^0_min(A|B)_ρ = H_min(A|B)_ρ, which fixes the non-smooth entropy inside (series-wide repair, CAPTAIN_BRIEF hard rule 7)
--   - correction: direct bound H^{ε₁}_min(Z|E) − 2 log(1/ε₂) + 1 ≤ ℓ^ε(Z|E) for every ρ_ZE ∈ S≤(H_ZE) → direct bound under the extra premise tr ρ_ZE = 1 (ρ.trace.re = 1 → …); the converse keeps the full S≤ domain; reason: counterexample: Z = E = ℂ, ρ_ZE = 0.1, ε = 0.5, ε₁ = ε₂ = 0.25 < √0.1; since σ_E is normalized, Δ(S|E)_{ρ^f} ≥ tr(π_S ⊗ σ_E) − tr ρ^f = 0.9 > ε for every f, so no protocol is ε-good and ℓ^ε = max ∅ = −∞, while H^{0.25}_min(Z|E) is finite. The bound also fails for some ρ_ZE with 1 − tr ρ ≤ ε: Z = E = ℂ, ρ_ZE = 0.8, ε = 0.9, ε₁ = 0.8943 < √0.8, ε₂ = 0.0057 gives H^{ε₁}_min(Z|E) ≥ −log 10⁻⁷ ≈ 23.25 (the state 10⁻⁷ lies in the ball), so the left side is ≥ 9.3, while ℓ^ε = log 10 ≈ 3.32 (only d_S ≤ 10 is ε-good). Failures occur at every trace tr ρ < 1, and no source evidence characterizes the sub-normalized pairs (ρ, ε) where the bound holds. The cited source of (8.7) [TSSR11] is for normalized states, and Theorem 8.1's setting (8.1) is normalized. Excluded cases: strictly sub-normalized ρ_ZE in the direct half (DISPROOF.md)
--   - reading: smoothing parameter √(2ε − ε²) of H_min (standing assumption ε < √tr ρ of Section 5.2.1, p. 73) → converse half under 2ε − ε² < tr ρ (equivalently √(2ε − ε²) < √tr ρ); reason: the thesis defines the ε-ball and smooth entropies only for ε < √tr ρ (Definition 5.1, standing assumption p. 73); for normalized ρ_ZE the premise always holds
--   - reading: for any ε₁, ε₂ s.t. ε₁ + ε₂ = ε → ∀ ε₁ ε₂, 0 ≤ ε₁ → 0 < ε₂ → ε₁ + ε₂ = ε; reason: smoothing parameters are ≥ 0 (Definition 5.2, 'ε ≥ 0'); log(1/ε₂) is finite only for ε₂ > 0
--   - encoding: finite-dimensional Hilbert spaces H_Z, H_B, H_E, H_M, H_S; operators, P(H), S=(H), S≤(H) → Matrix ι ι ℂ over finite index types (bipartite systems as product index types z × b); P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: min-, max- and smooth entropies with values in [−∞, +∞], binary log → EReal-valued condMin, condMax, smoothCondMin, smoothCondMax with Real.logb 2 and log₂ 0 = ⊥; reason: Lean convention for extended-real values; for the states of the theorem the entropies are finite, so no instance changes
--   - encoding: generalized fidelity as the supremum over embeddings (Definition 3.2) → genFidelity ρ τ = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ)), the closed form of Lemma 3.1; reason: Lemma 3.1 (p. 49) shows the two agree on S≤(H); every use is on S≤ arguments
--   - encoding: max (min) over the compact ε-ball in Definition 5.2 → sSup (sInf) over the ball in EReal; reason: the extrema are attained (compactness, p. 74), so max = sup and min = inf
--   - encoding: ρ_ZB classical on Z, ρ_ZB = Σ_z P_Z(z)|z⟩⟨z| ⊗ ρ^z_B (8.1) → IsClassicalOn ρ (block diagonal in the standard basis of H_Z), with P_Z(z)ρ^z_B = blockOf ρ z; reason: every block-diagonal state has the form (8.1) (P_Z(z) = tr of the block, ρ^z_B its normalization, arbitrary when P_Z(z) = 0) and conversely; same instances
--   - encoding: protocol = seed distribution P_F on a register F and functions f : Z → S; Δ(S|E) = min over σ_E ∈ S=(H_E); ℓ^ε = max{log d_S : ε-good} → seed set Fin k, functions Fin k → Z → Fin d; distUniform = sInf over normalized σ of genTraceDist; extractLen = sSup in EReal of log₂ d over ε-good protocols (−∞ if there is none); reason: a finite seed register is Fin k up to relabelling; the minimum over the compact set of normalized σ equals the infimum; a nonempty bounded set of values log₂ d is attained
-- source:
--   arXiv:1203.2142v2, Theorem 8.2, p. 134

import Mathlib
import Definitions.hex_8c.hex_79.Def_TomamichelThesis_Apps_Basic
import Definitions.hex_04.hex_9c.Def_TomamichelThesis_Apps_Protocols

set_option autoImplicit false

open Matrix ComplexOrder Filter

namespace TomamichelThesis.Apps

/-- **Theorem 8.2** (Tomamichel, arXiv:1203.2142v2, p. 134, PDF 140; corrected: the direct bound
for normalized `ρ_ZE`). Let `ρ_ZE ∈ S≤(H_ZE)` be classical on `Z` and let `0 < ε < 1`. Then
the maximal number `ℓ^ε(Z|E)_ρ` of ε-good extractable uniform bits satisfies

* (direct, (8.7)) if `tr ρ_ZE = 1`: `H^{ε₁}_min(Z|E)_ρ − 2 log(1/ε₂) + 1 ≤ ℓ^ε(Z|E)_ρ` for any
  `ε₁ ≥ 0`, `ε₂ > 0` with `ε₁ + ε₂ = ε`;
* (converse, (8.9)) if `√(2ε − ε²) < √tr ρ_ZE` (the smoothing range of Section 5.2.1):
  `ℓ^ε(Z|E)_ρ ≤ H^{√(2ε−ε²)}_min(Z|E)_ρ`.

The direct bound fails for strictly sub-normalized `ρ_ZE` with `1 − tr ρ_ZE > ε`: then
`Δ(S|E) ≥ 1 − tr ρ_ZE > ε` for every protocol, no protocol is ε-good and `ℓ^ε = −∞`. It also
fails for some `ρ_ZE` with `1 − tr ρ_ZE ≤ ε` (`ρ_ZE = 0.8` on `ℂ ⊗ ℂ`, `ε = 0.9`, `ε₁ = 0.8943`:
`H^{ε₁}_min ≥ 23.25` but `ℓ^ε = log 10`), so the direct bound is stated for normalized `ρ_ZE`.
The smooth entropies take the non-smooth entropy inside (Definition 5.2 corrected). -/
theorem theorem_8_2 {z e : Type} [Fintype z] [DecidableEq z] [Fintype e] [DecidableEq e]
    (ρ : Matrix (z × e) (z × e) ℂ) (hρ : IsSubnormalized ρ) (hcl : IsClassicalOn ρ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (ρ.trace.re = 1 → ∀ ε₁ ε₂ : ℝ, 0 ≤ ε₁ → 0 < ε₂ → ε₁ + ε₂ = ε →
      smoothCondMin ε₁ ρ + ((1 - 2 * Real.logb 2 (1 / ε₂) : ℝ) : EReal) ≤ extractLen ε ρ) ∧
    (2 * ε - ε ^ 2 < ρ.trace.re →
      extractLen ε ρ ≤ smoothCondMin (Real.sqrt (2 * ε - ε ^ 2)) ρ) := by sorry

end TomamichelThesis.Apps
