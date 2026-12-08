-- Prove2me | Theorems.hex_f3.hex_0f.Thm_RandomizedPF_eq_48_segment_bound
-- name    : RandomizedPF.eq_48_segment_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.515252+00:00
-- url     : https://prove2.me/theorems/f30f3bd8-60d0-5f15-884a-377449e711f6
-- title:
--   Eq. (48): one-segment diamond-norm bound for the randomized $(2k)$th-order formula
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian, $\Lambda=\max_j\|H_j\|$, $k\ge1$, $\tau\in\mathbb R$ and $\lambda=-i\tau$ (so $|\lambda|=|\tau|$). With $\mathcal V(\lambda)$ and $\mathcal S^\sigma_{2k}(\lambda)$ the channels of the unitaries $V(\lambda)$ and $S^\sigma_{2k}(\lambda)$,
--   $$\Bigl\|\mathcal V(\lambda)-\frac1{L!}\sum_{\sigma\in\mathrm{Sym}(L)}\mathcal S^\sigma_{2k}(\lambda)\Bigr\|_\diamond\le\frac{4(2\cdot5^{k-1}\Lambda|\lambda|L)^{4k+2}}{((2k+1)!)^2}\exp(4\cdot5^{k-1}\Lambda|\lambda|L)+\frac{2(2\cdot5^{k-1}\Lambda|\lambda|)^{2k+1}L^{2k}}{(2k-1)!}\exp(2\cdot5^{k-1}\Lambda|\lambda|L).$$
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - reading: Λ := max_j ‖H_j‖ (spectral norm) → maxNorm H = ⨆ j : Fin L, specNorm (H j); reason: equals the maximum for L ≥ 1; for L = 0 the maximum is undefined and the supremum is 0 (standing convention), where every operator in the statement is the identity and both sides vanish
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - reading: k ∈ ℕ (S_{2k} defined from S_2, p_k for k > 1) → 1 ≤ k; reason: the recursion (6)/(46) starts at S_2; S_0 is not defined in the paper
--   - encoding: the channel associated with a unitary U → unitaryChannel U : ρ ↦ U ρ U† (ℂ-linear map); reason: same map
--   - encoding: ‖E‖_⋄ = max{‖(E ⊗ 1_H)(Y)‖₁ : ‖Y‖₁ ≤ 1} (14) → published RandomDimReduction.Channel.diamond of the map: reference on the left, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand sides are nonnegative
--   - reading: λ in (48) (channels associated 'for λ = −it') → λ = −iτ with τ ∈ ℝ, |λ| written |τ|; reason: the channels are defined only for imaginary λ, where the operators are unitary (Theorem 2's convention)
-- source:
--   arXiv:1805.08385v2, Single-segment diamond bound, Eq. (48) (proof of Theorem 2, p. 11), p. 11

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Eq. (48), arXiv:1805.08385v2, p. 11 (proof of Theorem 2). For real `τ` (so `λ = −iτ`,
`|λ| = |τ|`) and `k ≥ 1`,
`‖Ad V(λ) − (1/L!) ∑_σ Ad S^σ_{2k}(λ)‖_⋄ ≤ 4(2·5^{k−1}Λ|λ|L)^{4k+2}/((2k+1)!)² · exp(4·5^{k−1}Λ|λ|L)
  + 2(2·5^{k−1}Λ|λ|)^{2k+1} L^{2k}/(2k−1)! · exp(2·5^{k−1}Λ|λ|L)`. -/
theorem eq_48_segment_bound {n : Type} [Fintype n] [DecidableEq n] {L : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian) (τ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    RandomDimReduction.Channel.diamond
        ⇑(unitaryChannel (idealEvolution H (-Complex.I * τ)) - suzukiChannel H k (-Complex.I * τ)) ≤
      ENNReal.ofReal
        (4 * (2 * 5 ^ (k - 1) * maxNorm H * |τ| * L) ^ (4 * k + 2) / ((2 * k + 1)! : ℝ) ^ 2 *
            Real.exp (4 * 5 ^ (k - 1) * maxNorm H * |τ| * L) +
          2 * (2 * 5 ^ (k - 1) * maxNorm H * |τ|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
              ((2 * k - 1)! : ℝ) *
            Real.exp (2 * 5 ^ (k - 1) * maxNorm H * |τ| * L)) := by sorry

end RandomizedPF
