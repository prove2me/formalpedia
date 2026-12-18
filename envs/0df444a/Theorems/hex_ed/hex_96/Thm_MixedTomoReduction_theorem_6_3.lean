-- Prove2me | Theorems.hex_ed.hex_96.Thm_MixedTomoReduction_theorem_6_3
-- name    : MixedTomoReduction.theorem_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:30.834829+00:00
-- url     : https://prove2.me/theorems/ed961775-4988-5c7d-97cf-2e5402c7ee96
-- title:
--   First moment of $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$: $\mathbf E[\hat\rho^{\lambda}_v]=\rho$
-- statement:
--   Let $n\ge1$ and let $\rho\in\mathbb C^{d\times d}$ be a mixed state. Let $\hat\rho^{\boldsymbol\lambda}_v$ be the output of $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$ (Figure 11): weak Schur sampling with outcome $\boldsymbol\lambda$, quasi-purification to $\tau_{\boldsymbol\lambda}(\rho)$ on $(\mathbb C^d\otimes\mathbb C^{\ell(\boldsymbol\lambda)})^{\otimes n}$, $\mathcal A_{\mathrm{GPS}}$ in dimension $d\,\ell(\boldsymbol\lambda)$, and tracing out the purifying register. Then
--   $$\mathbf E[\hat\rho^{\boldsymbol\lambda}_v]=\rho .$$
--
--   The quasi-purified estimator is unbiased.
--
--   Differences from the source:
--   - generalization: the fixed Schur transforms U^d_Schur and U^ℓ_Schur → every SchurTransform d n and every family of SchurTransforms ℓ n; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - generalization: n copies of a rank-r state (context of Section 6) → every mixed state ρ; reason: Mix⁺ purifies to dimension ℓ(λ) and never uses r
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 38, Theorem 6.3

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 6.3 (p. 38): `E[ρ̂^λ_v] = ρ` for `Mix⁺(A_GPS)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_6_3 (d n : ℕ) (hn : 1 ≤ n) (T : SchurTransform d n)
    (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    mixPlusMean T Tℓ ρ (fun _ v => traceB1 (gpsEst n v)) = ρ := by sorry

end MixedTomoReduction
