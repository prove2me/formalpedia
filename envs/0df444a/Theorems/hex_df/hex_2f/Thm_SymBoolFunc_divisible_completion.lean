-- Prove2me | Theorems.hex_df.hex_2f.Thm_SymBoolFunc_divisible_completion
-- name    : SymBoolFunc.divisible_completion
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:22.156017+00:00
-- url     : https://prove2.me/theorems/df2f3c71-61af-5355-bf55-dad25b3e13f6
-- title:
--   Lemma 6.5 (Completion)
-- statement:
--   Let $\tfrac14\le q<1$, let $K\ge0$ and $a_1,\dots,a_K\in\mathbb C$ with $0<|a_j|\le q$ for all $j$, and put $\mathcal D_1(z)=\prod_{j=1}^K(1-\overline{a_j}z)$ (so $\deg\mathcal D_1=K$). Let $N\ge K$ be an integer with
--   $$\epsilon_N:=\sqrt{2N}\,4^K\,q^{N/4}\;\le\;\frac18 .$$
--   Then there is a polynomial $\Theta\in\mathbb C[z]$ such that
--   1. $\mathcal D_1\mid\Theta$, $\deg\Theta\le N$ and $\Theta(0)=1$;
--   2. $\displaystyle\sum_{j=1}^{N}\bigl|[z^j]\Theta\bigr|\,q^{-j/4}\le\epsilon_N$;
--   3. the power series $\Theta^{-1}=\sum_j[z^j]\Theta^{-1}z^j$ satisfies: $\sum_{j\ge0}|[z^j]\Theta^{-1}|\,q^{-j/4}$ converges and
--   $$\sum_{j\ge0}\bigl|[z^j]\Theta^{-1}\bigr|\,q^{-j/4}\;\le\;\frac87 .$$
--
--   The polynomial $\Theta$ annihilates the outward modes (solutions of $\mathcal D_1(\mathsf S)\omega=0$) while staying close to $1$; it is the key input of Proposition 6.6 (Separation), where $\Theta(\mathsf S)$ removes $\omega$ from the observed data and $\Theta^{-1}$ recovers $v$.
--
--   **Formalization Note.** The manuscript assumes the $a_j$ distinct (and $K\ge1$); neither is needed. Summability of the reciprocal's weighted coefficient series is part of the conclusion.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.3, Lemma 6.5 (lem:divisible-completion). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ModelSpace.lean#L835-L1009

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

theorem divisible_completion {K : ℕ} {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1)
    (a : Fin K → ℂ) (haq : ∀ j, ‖a j‖ ≤ q) (ha0 : ∀ j, a j ≠ 0)
    {N : ℕ} (hN : K ≤ N)
    (hε : Real.sqrt (2 * N) * 4 ^ K * q ^ ((N : ℝ) / 4) ≤ 1 / 8) :
    ∃ Θ : ℂ[X], modelDen a ∣ Θ ∧ Θ.natDegree ≤ N ∧ Θ.coeff 0 = 1 ∧
      ∑ j ∈ Finset.Icc 1 N, ‖Θ.coeff j‖ * q ^ (-(j : ℝ) / 4) ≤
        Real.sqrt (2 * N) * 4 ^ K * q ^ ((N : ℝ) / 4) ∧
      Summable (fun j ↦ ‖rationalCoeff 1 Θ j‖ * q ^ (-(j : ℝ) / 4)) ∧
      ∑' j, ‖rationalCoeff 1 Θ j‖ * q ^ (-(j : ℝ) / 4) ≤ 8 / 7 := by sorry

end SymBoolFunc
