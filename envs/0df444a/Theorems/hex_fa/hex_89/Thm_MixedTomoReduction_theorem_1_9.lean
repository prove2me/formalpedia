-- Prove2me | Theorems.hex_fa.hex_89.Thm_MixedTomoReduction_theorem_1_9
-- name    : MixedTomoReduction.theorem_1_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:25.987565+00:00
-- url     : https://prove2.me/theorems/fa89e3d1-114a-5d5a-8312-4d9240c25d93
-- title:
--   Moments of the unbiased estimator $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$
-- statement:
--   Let $n\ge1$, $1\le r\le d$, and let $\rho\in\mathbb C^{d\times d}$ be a state of rank at most $r$. Let $\hat\rho^{\boldsymbol\lambda}_v$ be the output of $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$ on $\rho^{\otimes n}$. Then $\hat\rho^{\boldsymbol\lambda}_v$ is an unbiased estimator of $\rho$, and there is $\mathrm{Lower}_\rho\in\mathrm{SoS}(d)$ with
--   $$\mathbf E[\hat\rho^{\boldsymbol\lambda}_v\otimes\hat\rho^{\boldsymbol\lambda}_v]=\frac{n-1}{n}\rho^{\otimes2}+\frac1n(\rho\otimes I_d+I_d\otimes\rho)\cdot\mathrm{SWAP}+\frac{\mathbf E[\ell(\boldsymbol\lambda)]}{n^2}\,\mathrm{SWAP}-\mathrm{Lower}_\rho .$$
--
--   Since $\mathbf E[\ell(\boldsymbol\lambda)]\le\min\{r,2\sqrt n\}$, this improves Theorem 1.7 when $n=o(r^2)$ and yields the applications of Section 1.2.4.
--
--   Differences from the source:
--   - generalization: the fixed Schur transforms U^d_Schur and U^ℓ_Schur → every SchurTransform d n and every family of SchurTransforms ℓ n; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - generalization: ρ a rank-r state → ρ a state of rank at most r; reason: a state of rank ≤ r has a purification in ℂᵈ ⊗ ℂʳ, which is all the argument uses; rank exactly r is a special case
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 10, Theorem 1.9 (proved as Theorems 6.3 and 6.4)

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 1.9 (p. 10): `Mix⁺(A_GPS)` is unbiased, with the `E[ℓ(λ)]/n²` second-moment formula.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_1_9 (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) (hn : 1 ≤ n)
    (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (hrank : ρ.rank ≤ r) :
    mixPlusMean T Tℓ ρ (fun _ v => traceB1 (gpsEst n v)) = ρ ∧
    ∃ Lower ∈ SoS (Fin d),
      mixPlusMean T Tℓ ρ (fun _ v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        (((n : ℂ) - 1) / n) • tensor2 ρ ρ +
          ((n : ℂ)⁻¹) • ((tensor2 ρ 1 + tensor2 1 ρ) * swapOp (Fin d)) +
          ((expectedHeight T ρ : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Lower := by sorry

end MixedTomoReduction
