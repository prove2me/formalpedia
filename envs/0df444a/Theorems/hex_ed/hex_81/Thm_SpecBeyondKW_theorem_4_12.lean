-- Prove2me | Theorems.hex_ed.hex_81.Thm_SpecBeyondKW_theorem_4_12
-- name    : SpecBeyondKW.theorem_4_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:28.536508+00:00
-- url     : https://prove2.me/theorems/ed81f4dd-21f0-5e07-b0bf-ccbf58bc0414
-- title:
--   Theorem 4.12 — relative error bound for all Hermitian observables
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$. With probability at least $0.99$, for all Hermitian $O$ simultaneously,
--   $$|\mathrm{tr}(O(\hat\rho-\rho))|\le2C\sqrt{\tfrac dn\,\mathrm{rank}(O)\big(\mathrm{tr}(O^2\rho)+\tfrac dn\mathrm{tr}(O^2)\big)},\qquad C=432.$$
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS) purifying a rank-r state into ℂ^d⊗ℂ^r with r = rank ρ (Figure 4; full-rank purification r = d in Sections 6.2–6.3) → every r with rank ρ ≤ r ≤ d and every fixed purification ψ₀ ∈ ℂ^d⊗ℂ^r of ρ; reason: the proofs only use r ≤ d (ρ̂ ⪰ −(r/n)I ⪰ −(d/n)I, v ≤ 2d…); r = rank ρ and r = d are special cases, and the law does not depend on the purification
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: n copies → 0 < n; reason: Lemma 3.2 assumes n ≥ 1; the estimator divides by n
--   - encoding: C a universal constant "which we can take to be at most 432" → C = 432; reason: the bound is monotone in C, so "some C ≤ 432 works" and "432 works" are equivalent
--   - encoding: "with probability at least 0.99, for all …" (one event) → the measure of the set of outcomes satisfying the conjunction for all … is ≥ ENNReal.ofReal 0.99; reason: Lean convention; the measure is applied to a set (outer measure if it is not measurable)
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Theorem 4.12, p. 34 (PDF 34)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Theorem 4.12** (the relative error bound for higher-rank observables), arXiv:2607.27117v1, p. 34. Let
`ρ ∈ ℂ^{d×d}` be a mixed state and `ρ̂` is the output of `Mix(A_GPS)` on `n ≥ 1` copies of `ρ`, purifying into `ℂ^d ⊗ ℂ^r` for any
`r` with `rank ρ ≤ r ≤ d` (a purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r` of `ρ` is fixed; the law of `ρ̂` is
`mixJoint d r n ψ₀`, the output being `mixEst n v`). With probability at least `0.99`, for all Hermitian
operators `O` simultaneously,
`|tr(O(ρ̂ − ρ))| ≤ 2C √((d/n) · rank(O) · (tr(O²ρ) + (d/n) tr(O²)))`, `C = 432`. -/
theorem theorem_4_12 (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) :
    mixJoint d r n ψ₀ {p | ∀ O : Matrix (Fin d) (Fin d) ℂ, O.IsHermitian →
      |rtr (O * (mixEst n p.2 - ρ))| ≤ 2 * 432 *
        Real.sqrt ((d / n : ℝ) * O.rank * (rtr (O * O * ρ) + (d / n : ℝ) * rtr (O * O)))} ≥
      ENNReal.ofReal 0.99 := by sorry

end SpecBeyondKW
