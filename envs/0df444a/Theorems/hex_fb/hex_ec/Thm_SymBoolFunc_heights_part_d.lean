-- Prove2me | Theorems.hex_fb.hex_ec.Thm_SymBoolFunc_heights_part_d
-- name    : SymBoolFunc.heights_part_d
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.46596+00:00
-- url     : https://prove2.me/theorems/fbec45ee-6029-536a-8cc6-2d2bab9c41d5
-- title:
--   Proposition 6.7(d) from the envelopes (c)
-- statement:
--   Fix the standing data and central recurrence and a working block as in Section 4.7: an integer $t$ with $2t<n$, $u=n-2t$, $\kappa=u/n$ and $q_t=t/(n-t)$. Let $E:\mathbb Z\to\mathbb C$ be any two-sided sequence and $H_0\in\mathbb R$, and assume $0<\kappa\le1/128$ and the envelopes (6.8):
--   $$|E_{n-t-s}|\le e^{H_0-64\kappa s}\quad(1\le s<u),\qquad |E_{t-s}|\le e^{H_0+\kappa s/2},\ \ |E_{n-t+s}|\le e^{H_0+\kappa s/2}\quad(0\le s\le t).$$
--   Then
--   1. $\displaystyle\sum_{k=0}^{t}q_t^{\,t-k}|E_k|\le\frac{e^{H_0}}{\kappa}$;
--   2. $\displaystyle\sum_{k=n-t}^{n}q_t^{\,k-(n-t)}|E_k|\le\frac{e^{H_0}}{\kappa}$;
--   3. $\displaystyle\sum_{t<k<n-t}q_t^{-(n-t-k)}|E_k|\le\frac{e^{H_0}}{\kappa}$;
--   4. $q_t\le e^{-2\kappa}$ and $q_t^{-1}\le e^{2.01\kappa}$.
--
--   This derives part (d) of Proposition 6.7 (Heights), the weighted sums (6.9), from part (c).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.5, proof of Proposition 6.7 (Heights), part (d). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Heights.lean#L516-L604

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem heights_part_d {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}
    {W : WorkingBlock C} (E : ℤ → ℂ) (H₀ : ℝ) (hκ0 : 0 < W.kappa) (hκ1 : W.kappa ≤ 1 / 128)
    (hc1 : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (H₀ - 64 * W.kappa * s))
    (hc2 : ∀ s : ℕ, s ≤ W.t → ‖E ((W.t : ℤ) - s)‖ ≤ Real.exp (H₀ + W.kappa * s / 2) ∧
      ‖E ((n : ℤ) - W.t + s)‖ ≤ Real.exp (H₀ + W.kappa * s / 2)) :
    ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖E k‖ ≤ Real.exp H₀ / W.kappa ∧
      ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖E k‖ ≤ Real.exp H₀ / W.kappa ∧
      ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖E k‖ ≤ Real.exp H₀ / W.kappa ∧
      W.qt ≤ Real.exp (-2 * W.kappa) ∧ W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa) := by sorry

end SymBoolFunc
