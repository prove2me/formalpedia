-- Prove2me | Theorems.hex_e6.hex_28.Thm_RandomizedPF_theorem_2
-- name    : RandomizedPF.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:57.656108+00:00
-- url     : https://prove2.me/theorems/e6288aed-2d5a-5ffe-81c0-4061361cba80
-- title:
--   Theorem 2 (randomized higher-order error bound)
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian $n\times n$ matrices, $t\in\mathbb R$, $V(-it)=\exp(-it\sum_jH_j)$, $k\ge1$, $S^\sigma_{2k}$ the permuted $(2k)$th-order formula (46) with $p_k=1/(4-4^{1/(2k-1)})$, $r\ge1$ and $\Lambda=\max_j\|H_j\|$. With $\mathcal V$, $\mathcal S^\sigma_{2k}$ the channels of the unitaries,
--   $$\Bigl\|\mathcal V(-it)-\Bigl(\frac1{L!}\sum_{\sigma\in\mathrm{Sym}(L)}\mathcal S^\sigma_{2k}(-it/r)\Bigr)^r\Bigr\|_\diamond\le\frac{4(2\cdot5^{k-1}\Lambda|t|L)^{4k+2}}{((2k+1)!)^2r^{4k+1}}\exp\Bigl(4\cdot5^{k-1}\frac{\Lambda|t|L}{r}\Bigr)+\frac{2(2\cdot5^{k-1}\Lambda|t|)^{2k+1}L^{2k}}{(2k-1)!\,r^{2k}}\exp\Bigl(2\cdot5^{k-1}\frac{\Lambda|t|L}{r}\Bigr),$$
--   where the $r$-th power is $r$-fold composition (a fresh uniformly random permutation in each segment).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - reading: Λ := max_j ‖H_j‖ (spectral norm) → maxNorm H = ⨆ j : Fin L, specNorm (H j); reason: equals the maximum for L ≥ 1; for L = 0 the maximum is undefined and the supremum is 0 (standing convention), where every operator in the statement is the identity and both sides vanish
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - encoding: the channel associated with a unitary U → unitaryChannel U : ρ ↦ U ρ U† (ℂ-linear map); reason: same map
--   - encoding: ‖E‖_⋄ = max{‖(E ⊗ 1_H)(Y)‖₁ : ‖Y‖₁ ≤ 1} (14) → published RandomDimReduction.Channel.diamond of the map: reference on the left, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand sides are nonnegative
--   - reading: k ∈ ℕ (S_{2k} defined from S_2, p_k for k > 1) → 1 ≤ k; reason: the recursion (6)/(46) starts at S_2; S_0 is not defined in the paper
--   - reading: r ∈ ℕ → 1 ≤ r; reason: r = 0 leaves −it/r undefined; Theorem 1 states 'a positive integer'
--   - reading: 'for time t' → t ∈ ℝ; reason: Theorem 1 states t ∈ ℝ; for non-real t the operators are not unitary and no channels are associated
--   - encoding: (1/L! Σ_σ S^σ_{2k}(−it/r))^r of channels → (suzukiChannel H k (−it/r))^r in Module.End (r-fold composition); reason: same channel
-- source:
--   arXiv:1805.08385v2, Theorem 2, p. 11

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Theorem 2 (randomized higher-order error bound), arXiv:1805.08385v2, p. 11, Eq. (47). Let
`H_1, …, H_L` be Hermitian, `t ∈ ℝ`, `k ≥ 1`, `r ≥ 1`, `Λ = max_j ‖H_j‖`, `V(−it) = exp(−it ∑_j H_j)`
and `S^σ_{2k}` the permuted Suzuki formula (46). Then
`‖Ad V(−it) − ((1/L!) ∑_{σ ∈ Sym(L)} Ad S^σ_{2k}(−it/r))^r‖_⋄
  ≤ 4(2·5^{k−1}Λ|t|L)^{4k+2}/(((2k+1)!)² r^{4k+1}) · exp(4·5^{k−1}Λ|t|L/r)
  + 2(2·5^{k−1}Λ|t|)^{2k+1} L^{2k}/((2k−1)! r^{2k}) · exp(2·5^{k−1}Λ|t|L/r)`. -/
theorem theorem_2 {n : Type} [Fintype n] [DecidableEq n] {L : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian) (t : ℝ) (k r : ℕ)
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    RandomDimReduction.Channel.diamond
        ⇑(unitaryChannel (idealEvolution H (-Complex.I * t)) -
          suzukiChannel H k (-Complex.I * t / r) ^ r) ≤
      ENNReal.ofReal
        (4 * (2 * 5 ^ (k - 1) * maxNorm H * |t| * L) ^ (4 * k + 2) /
              (((2 * k + 1)! : ℝ) ^ 2 * (r : ℝ) ^ (4 * k + 1)) *
            Real.exp (4 * 5 ^ (k - 1) * maxNorm H * |t| * L / r) +
          2 * (2 * 5 ^ (k - 1) * maxNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
              (((2 * k - 1)! : ℝ) * (r : ℝ) ^ (2 * k)) *
            Real.exp (2 * 5 ^ (k - 1) * maxNorm H * |t| * L / r)) := by sorry

end RandomizedPF
