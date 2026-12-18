-- Prove2me | Theorems.hex_f7.hex_ba.Thm_SpecBeyondKW_lemma_5_6
-- name    : SpecBeyondKW.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:20.214482+00:00
-- url     : https://prove2.me/theorems/f7ba1e69-682d-5898-8eb2-41550315eb7b
-- title:
--   Lemma 5.6 — the sub-normalized moment estimator: unbiased, variance bound
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state, $\Pi$ a projector and $\sigma=\Pi\rho\Pi$. Given $n$ copies of $\rho$, the $k$-th moment estimator $\hat p_k(\sigma)$ of Definition 5.5 is unbiased for $\mathrm{tr}(\sigma^k)$ whenever $k\le n$. Moreover, when $k\le\sqrt n$,
--   $$\mathrm{Var}[\hat p_k(\sigma)]\le\frac{100\cdot2^{6k}k^{8k}}{n^k}+\frac{100\cdot2^{6k}k^{8k}}{n}\mathrm{tr}(\sigma^{2k-1}).$$
--
--   Differences from the source:
--   - encoding: k-th moment estimator → k ≥ 1; reason: k-cycles and the k-th moment are defined for k ≥ 1 only
--   - encoding: Definition 5.5 via weak Schur sampling and p#_(k)(λ)/n^{↓k} → momentLaw: measuring the observable O_k on τ^{⊗m} and returning (m^{↓k}/n^{↓k})·eigenvalue; reason: Eq. (11) (quoted from [BOW19]) and Definition 3.10 identify the two procedures
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 5.6, p. 40 (PDF 40)

import Mathlib
import Definitions.hex_ea.hex_97.Def_SpecBeyondKW_MomentEstimator

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 5.6** (bounds on the moment estimator), arXiv:2607.27117v1, p. 40. Let `ρ ∈ ℂ^{d×d}` be a mixed state,
`Π` a projector, `σ = ΠρΠ`, and `p̂_k(σ)` the `k`-th moment estimator of Definition 5.5 on `n`
copies of `ρ` (`k ≥ 1`; law `momentLaw n ![k] ρ Π`, coordinate `0`). Then `p̂_k(σ)` is unbiased for
`tr(σᵏ)` whenever `k ≤ n`, and when `k ≤ √n`,
`Var[p̂_k(σ)] ≤ 100 · 2^{6k} k^{8k} / nᵏ + (100 · 2^{6k} k^{8k} / n) · tr(σ^{2k−1})`. -/
theorem lemma_5_6 (d n k : ℕ) (ρ P : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hP : IsProjector P) (hk : 1 ≤ k) :
    (k ≤ n → ∫ p, p 0 ∂(momentLaw n (fun _ : Fin 1 => k) ρ P) = rtr ((P * ρ * P) ^ k)) ∧
      ((k : ℝ) ≤ Real.sqrt n →
        ProbabilityTheory.variance (fun p : Fin 1 → ℝ => p 0) (momentLaw n (fun _ : Fin 1 => k) ρ P) ≤
          100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k +
            100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * rtr ((P * ρ * P) ^ (2 * k - 1))) := by sorry

end SpecBeyondKW
