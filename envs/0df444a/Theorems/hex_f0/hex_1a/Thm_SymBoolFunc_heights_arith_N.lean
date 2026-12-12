-- Prove2me | Theorems.hex_f0.hex_1a.Thm_SymBoolFunc_heights_arith_N
-- name    : SymBoolFunc.heights_arith_N
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.869588+00:00
-- url     : https://prove2.me/theorems/f01ad53f-acd4-523b-a26e-f03b24bc31f7
-- title:
--   Arithmetic check of the condition $N+a\le B$ of Proposition 6.6 in the heights proof
-- statement:
--   **Constants.** $c_1=e^{-3/2}/32$ and $C_d=4(10+224e^{3})$ are the constants of Theorem 4.1 (Central recurrence); $C_h$ (and $C_T$) are the positive constants of Proposition 5.8 (Standing bounds), fixed once and for all; $c_\eta=\min(1,c_1)/400$; $C_K=C_T/(c_\eta c_1)$.
--
--   Let $N,d_A,K,M,\ell,\Lambda,w,u,n,\sigma,S$ be real numbers such that
--   $$M\ge2,\quad \ell>1,\quad \Lambda\ge1,\quad w\ge1,\quad n>0,\quad \sigma=\frac{128u}{n},\quad S=\frac{u^2}{n},$$
--   $$\sigma N\le6K+32\ell+\sigma,\qquad \frac{c_1^2}{4}\,w^2\,\Lambda\ell M\le S,\qquad K\le C_K M\ell,\qquad d_A\le2C_dM^2\ell,$$
--   $$u=w\,c_1M^2\Lambda\ell,\qquad \Lambda\ge\frac{6C_K+32}{16c_1^2},\qquad \Lambda\ge\frac{4C_d+1}{c_1}.$$
--   Then
--   $$N+d_A+1\;\le\;u .$$
--
--   In the proof of Proposition 6.7(b), Proposition 6.6 is applied to the block $I$ with $B=u-1$ and $a=d_A$; this lemma verifies its condition $N+a\le B$ from (6.5) for large $\Lambda$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.5, proof of Proposition 6.7 (Heights), part (b), verification of (6.5); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Heights.lean#L955-L1003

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

theorem heights_arith_N {N dA K M ℓ Λ w u n σ Sg : ℝ} (hM : 2 ≤ M) (hℓ : 1 < ℓ) (hΛ : 1 ≤ Λ)
    (hw : 1 ≤ w) (hσN : σ * N ≤ 6 * K + 32 * ℓ + σ) (hσ : σ = 128 * u / n) (hn : 0 < n)
    (hSg : Sg = u ^ 2 / n) (hSlo : cOne ^ 2 / 4 * w ^ 2 * (Λ * ℓ * M) ≤ Sg)
    (hK : K ≤ hgtCK * (M * ℓ)) (hdA : dA ≤ 2 * CDeg * M ^ 2 * ℓ)
    (hu : u = w * (cOne * M ^ 2 * (Λ * ℓ)))
    (hΛa : (6 * hgtCK + 32) / (16 * cOne ^ 2) ≤ Λ) (hΛb : (4 * CDeg + 1) / cOne ≤ Λ) :
    N + dA + 1 ≤ u := by sorry

end SymBoolFunc
