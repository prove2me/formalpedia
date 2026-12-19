-- Prove2me | Theorems.hex_ed.hex_b5.Thm_UniformKIV_lemma_A_2
-- name    : UniformKIV.lemma_A_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:10.504386+00:00
-- url     : https://prove2.me/theorems/edb56943-fd7e-543d-8854-9e9c350ed8ca
-- title:
--   Point estimate (closed form of the KIV estimator)
-- statement:
--   For every sample of size $n\ge1$ and all $\lambda,\mu>0$: the empirical objective $\|(\hat S_z+\mu)^{-1/2}E_n\{(Y-h(X))\phi(Z)\}\|^2+\lambda\|h\|^2$ has exactly one minimizer $\hat h$, and for every $x$, $\hat h(x)=K_{xX}\{K_{ZZ}(K_{ZZ}+n\mu)^{-1}K_{XX}+n\lambda\}^{-1}K_{ZZ}(K_{ZZ}+n\mu)^{-1}Y$.
--
--   Differences from the source:
--   - reading: the point estimator to (3) → the unique minimizer of the empirical analogue of (3) (proof, p. 28), evaluated at every x; reason: the estimator is defined as that minimizer
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
--   - encoding: i.i.d. sample (Z_i, X_i, Y_i), i = 1..n → a sample D : Fin n → 𝒵 × 𝒳 × ℝ with the product law sampleLaw M n = P^{⊗n}; reason: standard encoding of an i.i.d. sample
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Lemma A.2, p. 28

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-- **Lemma A.2** (Point estimate). Lob, Singh and Vijaykumar, *Uniform inference for kernel
instrumental variable regression*, arXiv:2511.21603v3, Lemma A.2, p. 28 (PDF 28).

For all `λ, µ > 0` the point estimator to (3) (the minimizer of its empirical analogue) is
`ĥ(x) = K_xX {K_ZZ(K_ZZ+nµ)^{-1} K_XX + nλ}^{-1} K_ZZ(K_ZZ+nµ)^{-1} Y`.

**Formalization Note.** For every sample `D` of size `n ≥ 1`: the empirical objective
`‖(Ŝ_z+µ)^{-1/2} E_n{(Y - h(X)) ϕ(Z)}‖² + λ‖h‖²` (proof, p. 28) has exactly one minimizer, the
operator-form estimator `hHat`, and its evaluation `ĥ(x) = ⟪ĥ, ψ(x)⟫` equals Algorithm 1's closed
form `alg1` at every `x`. The statement is deterministic (it holds for every sample). -/
theorem lemma_A_2 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (hn : 0 < n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    (∀ h : Hx, IsMinOn (empObj M n D μ lam) Set.univ h ↔ h = hHat M n D μ lam) ∧
      ∀ x : 𝒳, ⟪hHat M n D μ lam, M.ψ x⟫_ℝ = alg1 M n D μ lam x := by sorry

end UniformKIV
