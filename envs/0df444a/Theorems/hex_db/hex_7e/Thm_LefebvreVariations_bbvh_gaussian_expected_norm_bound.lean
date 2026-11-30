-- Prove2me | Theorems.hex_db.hex_7e.Thm_LefebvreVariations_bbvh_gaussian_expected_norm_bound
-- name    : LefebvreVariations.bbvh_gaussian_expected_norm_bound
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:54:34.324364+00:00
-- url     : https://prove2.me/theorems/db7eb4c6-e9b8-4309-84bb-0b93d9b5ea0c
-- title:
--   Lefebvre's variations, No. 351 — on a theme by Bandeira, Boedihardjo and van Handel: the expected spectral norm of a Gaussian random matrix is at most the free-probability bound
-- statement:
--   There is a universal constant $C>0$ such that, for all data as below,
--   $$\mathbf E\,\|X\|\ \le\ b .$$
--
--   Let $D\ge 2$, let $\iota$ be a finite index set, let $A_0$ and $A_i$ ($i\in\iota$) be arbitrary complex $D\times D$ matrices, and let $X=A_0+\sum_i g_iA_i$ with $g_i$ i.i.d. real standard Gaussians. Put
--   $$s_1=\Big\|\sum_i A_i^*A_i\Big\|^{1/2},\quad s_2=\Big\|\sum_i A_iA_i^*\Big\|^{1/2},\quad \sigma=\max(s_1,s_2),\quad \sigma_*=\sup_{\|v\|=\|w\|=1}\Big(\sum_i|\langle v,A_iw\rangle|^2\Big)^{1/2},$$
--   $v=\|\mathrm{Cov}\|^{1/2}$ where $\mathrm{Cov}_{(j,k),(l,m)}=\sum_i (A_i)_{jk}\overline{(A_i)_{lm}}$, and
--   $$b=\|A_0\|+s_1+s_2+C\,v^{1/2}\sigma^{1/2}(\log D)^{3/4}.$$
--
--   This is the expectation half of the sharp norm bound for Gaussian random matrices of Bandeira, Boedihardjo and van Handel (intrinsic freeness): the logarithmic factor of noncommutative Khintchine is replaced by the norm of the free model, which Pisier's lemma bounds by $\|A_0\|+s_1+s_2$. The tail estimate of the same corollary is not part of this statement.
--
--   **Formalization Note** Matrices are `Matrix (Fin D) (Fin D) ℂ` with `2 ≤ D`; `ι` is a `Fintype`; norms are operator norms via `toEuclideanCLM`; `σStar` is a supremum over unit vectors of `EuclideanSpace ℂ (Fin D)`; the measure is `Measure.pi fun _ => gaussianReal 0 1`. The constant `C` is existentially quantified, positive and independent of `D`, `ι`, `A_0`, `A_i`. The empty index set is allowed (then `X=A_0` and `b=‖A_0‖`). The integral is the Bochner integral of `g ↦ ‖X g‖` over the Gaussian product measure.
--
--   **Why this is a variation.** This varies Corollary 2.2 with Lemma 2.5 of Bandeira, Boedihardjo and van Handel (Invent. Math. 2023), the open platform theorem BandeiraBoedihardjoVanHandel.prob_norm_gaussian_gt_le_and_integral_norm_le, whose conclusion is a conjunction of a tail bound and an expectation bound sharing one constant C. This statement keeps only the expectation bound E||X|| <= b (second conjunct, with its own existential constant), so it is strictly weaker than the parent, which also asserts the Gaussian tail bound; it is not formally linked to it. Truth rests on the paper's Corollary 2.2 and Lemma 2.5, which I read, and on the parent being a faithful transcription of them.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Bandeira, A. S., Boedihardjo, M. T. and van Handel, R., Matrix concentration inequalities and free probability, Invent. Math. 234 (2023) 419-487, doi:10.1007/s00222-023-01204-6 (arXiv:2108.06312v2, page numbers of the arXiv version), Corollary 2.2 (p. 10) combined with Lemma 2.5 (Pisier, p. 11), model (2.1) on p. 9. Read in the arXiv PDF: Corollary 2.2 states P[||X|| > ||X_free|| + C v~(X)(log d)^(3/4) + C sigma_*(X) t] <= exp(-t^2) for all t >= 0, and moreover E||X|| <= ||X_free|| + C v~(X)(log d)^(3/4); Lemma 2.5 gives ||X_free|| <= ||A_0|| + ||sum A_i^* A_i||^(1/2) + ||sum A_i A_i^*||^(1/2).

import Mathlib

set_option autoImplicit false

open Matrix ComplexConjugate MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace LefebvreVariations

theorem bbvh_gaussian_expected_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (ι : Type) [Fintype ι]
      (A₀ : Matrix (Fin D) (Fin D) ℂ) (A : ι → Matrix (Fin D) (Fin D) ℂ), 2 ≤ D →
      let X : (ι → ℝ) → Matrix (Fin D) (Fin D) ℂ := fun g => A₀ + ∑ i, (g i : ℂ) • A i
      let γ : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1
      let s₁ : ℝ := Real.sqrt ‖toEuclideanCLM (𝕜 := ℂ) (∑ i, (A i)ᴴ * A i)‖
      let s₂ : ℝ := Real.sqrt ‖toEuclideanCLM (𝕜 := ℂ) (∑ i, A i * (A i)ᴴ)‖
      let σ : ℝ := max s₁ s₂
      let σStar : ℝ := ⨆ (v : EuclideanSpace ℂ (Fin D)) (w : EuclideanSpace ℂ (Fin D))
        (_ : ‖v‖ = 1 ∧ ‖w‖ = 1),
        Real.sqrt (∑ i, ‖⟪v, toEuclideanCLM (𝕜 := ℂ) (A i) w⟫_ℂ‖ ^ 2)
      let Cov : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
        fun p q => ∑ i, A i p.1 p.2 * conj (A i q.1 q.2)
      let v : ℝ := Real.sqrt ‖toEuclideanCLM (𝕜 := ℂ) Cov‖
      let bound : ℝ := ‖toEuclideanCLM (𝕜 := ℂ) A₀‖ + s₁ + s₂ +
        C * Real.sqrt v * Real.sqrt σ * Real.log D ^ ((3 : ℝ) / 4)
      ∫ g, ‖toEuclideanCLM (𝕜 := ℂ) (X g)‖ ∂γ ≤ bound := by
  sorry

end LefebvreVariations
