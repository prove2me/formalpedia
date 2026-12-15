-- Prove2me | Theorems.hex_fc.hex_a9.Thm_SpecBeyondKW_corollary_4_10
-- name    : SpecBeyondKW.corollary_4_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:44.510233+00:00
-- url     : https://prove2.me/theorems/fca9d5d8-e53e-561a-9c02-52fe2efdfccb
-- title:
--   Corollary 4.10 — relative error bound in terms of ⟨w|ρ̂|w⟩ (corrected: positive part of ⟨w|ρ̂|w⟩)
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$. With probability at least $0.99$, for all pure states $|w\rangle$,
--   $$|\langle w|(\hat\rho-\rho)|w\rangle|\le C'\sqrt{\tfrac dn\big(\max(\langle w|\hat\rho|w\rangle,0)+\tfrac dn\big)},\qquad C'=C\sqrt{C^2+2},\ C=432.$$
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS) purifying a rank-r state into ℂ^d⊗ℂ^r with r = rank ρ (Figure 4; full-rank purification r = d in Sections 6.2–6.3) → every r with rank ρ ≤ r ≤ d and every fixed purification ψ₀ ∈ ℂ^d⊗ℂ^r of ρ; reason: the proofs only use r ≤ d (ρ̂ ⪰ −(r/n)I ⪰ −(d/n)I, v ≤ 2d…); r = rank ρ and r = d are special cases, and the law does not depend on the purification
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: n copies → 0 < n; reason: Lemma 3.2 assumes n ≥ 1; the estimator divides by n
--   - encoding: C a universal constant "which we can take to be at most 432" → C = 432; reason: the bound is monotone in C, so "some C ≤ 432 works" and "432 works" are equivalent
--   - encoding: "with probability at least 0.99, for all …" (one event) → the measure of the set of outcomes satisfying the conjunction for all … is ≥ ENNReal.ofReal 0.99; reason: Lean convention; the measure is applied to a set (outer measure if it is not measurable)
--   - correction: ⟨w|ρ̂|w⟩ + d/n under the square root → max(⟨w|ρ̂|w⟩, 0) + d/n; reason: the proof’s last step C√((d/n)(2x + (C²+2)d/n)) ≤ C′√((d/n)(x + d/n)) needs x = ⟨w|ρ̂|w⟩ ≥ 0, and ρ̂ has negative eigenvalues (p. 48); the printed claim is false; for a state of rank r = d − 1 purified into ℂ^d⊗ℂ^r (Figure 4), tr₂|v⟩⟨v| has rank ≤ r < d for every outcome, so some unit w has ⟨w|ρ̂|w⟩ = −r/n; then |⟨w|(ρ̂ − ρ)|w⟩| ≥ (d − 1)/n while the printed right side is C′√((d/n)(1/n)) = C′√d/n, smaller once d − 1 > C′√d (e.g. d ≥ 4·10¹⁰ for C′ = 432√(432²+2)), on every outcome, for every n ≥ 1 and for any universal C′ (DISPROOF.md); the paper’s proof needs x ≥ 0 in its last step; with the positive part the proof goes through verbatim and every use (Lemma 6.9, Proposition 6.11) only needs it
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Corollary 4.10, p. 33 (PDF 33)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Corollary 4.10** (a relative error bound scaling with `⟨w|ρ̂|w⟩`; corrected), arXiv:2607.27117v1, p. 33. Let
`ρ ∈ ℂ^{d×d}` be a mixed state and `ρ̂` is the output of `Mix(A_GPS)` on `n ≥ 1` copies of `ρ`, purifying into `ℂ^d ⊗ ℂ^r` for any
`r` with `rank ρ ≤ r ≤ d` (a purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r` of `ρ` is fixed; the law of `ρ̂` is
`mixJoint d r n ψ₀`, the output being `mixEst n v`). With probability at least `0.99`, for all pure states
`|w⟩` simultaneously,
`|⟨w|(ρ̂ − ρ)|w⟩| ≤ C′ √((d/n)(max(⟨w|ρ̂|w⟩, 0) + d/n))`, `C′ = C √(C² + 2)`, `C = 432`.
The paper prints `⟨w|ρ̂|w⟩` in place of `max(⟨w|ρ̂|w⟩, 0)`; its proof's last step needs
`⟨w|ρ̂|w⟩ ≥ 0`, and `ρ̂` can have negative eigenvalues. The printed form is false: for
`rank ρ = r = d − 1` some unit `w` has `⟨w|ρ̂|w⟩ = −r/n` on every outcome, and the printed bound
fails once `d − 1 > C′ √d`. -/
theorem corollary_4_10 (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) :
    mixJoint d r n ψ₀ {p | ∀ w : Fin d → ℂ, IsUnitVec w →
      |expect (mixEst n p.2 - ρ) w| ≤ 432 * Real.sqrt (432 ^ 2 + 2) *
        Real.sqrt ((d / n : ℝ) * (max (expect (mixEst n p.2) w) 0 + d / n))} ≥
      ENNReal.ofReal 0.99 := by sorry

end SpecBeyondKW
