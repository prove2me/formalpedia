-- Prove2me | Theorems.hex_f3.hex_ba.Thm_QMAQCMASpecForr_lemma_12_11
-- name    : QMAQCMASpecForr.lemma_12_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:13.534487+00:00
-- url     : https://prove2.me/theorems/f3ba5880-dd2d-5230-9a9b-e753ee91fe32
-- title:
--   Lemma 12.11 (corrected: M ≥ 1) (p. 66): a multivariate polynomial approximates ∏ e_{x_i}(W_i) on r-condensates
-- statement:
--   There is an absolute constant $C$ such that for all $T\ge1$, all pairwise commuting $W_1,\dots,W_T\succeq0$ satisfying (125a)-(125b) with a constant $M\ge1$, every $r\ge0$, $\varepsilon\in(0,1)$ and $\mathbf x\in\{0,1\}^T$, there is a multivariate polynomial $\mathrm{AKraus}_{\varepsilon,\mathbf x}$ of total degree at most $CMT^3\max(1,\ln T)\max(1,\ln(1/\varepsilon))^2(r+1)$ with $\big\|\big(\prod_{i=1}^Te_{x_i}(W_i)-\mathrm{AKraus}_{\varepsilon,\mathbf x}(W_1,\dots,W_T)\big)\mathrm{Con}_r\big\|_{op}\le\varepsilon$ (151).
--
--   Differences from the source:
--   - correction: constant M > 0 → M >= 1; reason: counterexample for small M (for every C): T = 1, x = (0), W = delta * N_exc, r = 1, eps = (1 - e^{-kappa delta})/4: e_0(W)Con_1 has eigenvalues 0 and 1 - e^{-kappa delta}, so a constant polynomial errs by >= 2 eps, and C * delta * 2 * max(1, ln(1/eps))^2 < 1 for delta small (delta ln^2(1/delta) -> 0), forcing degree 0. Same root cause as Lemma 12.10. Excluded cases: 0 < M < 1
--   - correction: prod_{i=0}^T e_{x_i}(W_i) → prod_{i=1}^T; reason: typo: W_0 is undefined; x in {0,1}^T
--   - reading: eps quantified only through the subscript of AKraus_{eps,x} → for every eps in (0,1); reason: the proof uses eps < 1
--   - reading: O(M T^3 ln(T) ln^2(1/eps)(r+1)) → at most C * M T^3 ln(T) ln^2(1/eps)(r+1) with one absolute constant C, ln x replaced by max(1, ln x); reason: Section 5.1 defines O(.) for one-variable functions only; the constant must not depend on the other parameters (it is applied uniformly in the proofs)
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
-- source:
--   arXiv:2511.09551v2, Lemma 12.11, p. 66

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 12.11 (corrected: `M ≥ 1`)** (arXiv:2511.09551v2, p. 66). There is an absolute constant
`C` such that for all pairwise commuting `W₁, …, W_T ⪰ 0` satisfying (125a)–(125b) with a constant
`M ≥ 1`, every `r ≥ 0`, `ε ∈ (0, 1)` and `𝐱 ∈ {0,1}^T` there is a multivariate polynomial
`AKraus_{ε,𝐱}` of total degree at most `C M T³ max(1, ln T) max(1, ln(1/ε))² (r+1)` with
`‖(∏_{i=1}^T e_{x_i}(W_i) − AKraus_{ε,𝐱}(W₁, …, W_T)) · Con_r‖_op ≤ ε` (151). -/
theorem lemma_12_11 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ T : ℕ), 1 ≤ n → 1 ≤ ℓ → 1 ≤ T → ∀ (M : ℝ), 1 ≤ M →
      ∀ W : Fin T → Matrix (Fock n ℓ) (Fock n ℓ) ℂ, (∀ i, (W i).PosSemidef) →
      (∀ i j, Commute (W i) (W j)) → (∀ i, Pred127 M (W i)) →
      ∀ (r : ℕ) (ε : ℝ), 0 < ε → ε < 1 → ∀ x : Fin T → Bool,
        ∃ P : MvPolynomial (Fin T) ℝ,
          (P.totalDegree : ℝ) ≤ C * M * (T : ℝ) ^ 3 * max 1 (Real.log T) *
            (max 1 (Real.log (1 / ε))) ^ 2 * (r + 1) ∧
          opNorm ((oprod (fun i => eOp (x i) (W i)) - mvEvalOps P W) * Con (r : ℝ)) ≤ ε := by sorry

end QMAQCMASpecForr
