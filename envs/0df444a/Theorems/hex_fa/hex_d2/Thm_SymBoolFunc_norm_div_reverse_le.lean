-- Prove2me | Theorems.hex_fa.hex_d2.Thm_SymBoolFunc_norm_div_reverse_le
-- name    : SymBoolFunc.norm_div_reverse_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:15.800108+00:00
-- url     : https://prove2.me/theorems/fad20575-39c5-5a19-a104-7815f8f59fca
-- title:
--   Blaschke bound for $N/P^{\rm rev}$ inside the disk $|z|<R_0$
-- statement:
--   Let $N,P$ be complex polynomials with $P$ monic, and let $P^{\rm rev}(z)=z^{\deg P}P(1/z)$. Let $R_0>0$ and suppose every root $a$ of $P$ satisfies $|a|>R_0^{-1}$, so that the zeros $1/a$ of $P^{\rm rev}$ lie in the open disk $|z|<R_0$. Suppose $|N(w)/P^{\rm rev}(w)|\le E_0$ for every $w$ with $|w|=R_0$. Then for every $z$ with $|z|<R_0$ and $z\ne a^{-1}$ for every root $a$,
--   $$\Bigl|\frac{N(z)}{P^{\rm rev}(z)}\Bigr|\le E_0\exp\Bigl(\sum_{a}g(z,a^{-1})\Bigr),\qquad g(z,b)=\log\Bigl|\frac{R_0^2-\overline bz}{R_0(z-b)}\Bigr|,$$
--   where the sum runs over the roots $a$ of $P$ counted with multiplicity.
--
--   In the proof of Lemma 7.4 this is the step that multiplies $R_v$ by the Blaschke product $\prod_jR_0(z-b_j)/(R_0^2-\overline{b_j}z)$ and applies the maximum principle, giving $|R_v(z)|\le e^{C_EM\ell+G(z)}$ from Proposition 6.7(f).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.4, Blaschke step in the proof of Lemma 7.4 (lem:far-sector). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RectangleContours.lean#L277-L377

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
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays

namespace SymBoolFunc

open Polynomial Finset
open scoped Real Interval

open scoped ComplexConjugate

theorem norm_div_reverse_le {N P : ℂ[X]} (hPm : P.Monic) {R₀ E₀ : ℝ} (hR₀ : 0 < R₀)
    (hb : ∀ a ∈ P.roots, R₀⁻¹ < ‖a‖)
    (hE : ∀ w : ℂ, ‖w‖ = R₀ → ‖N.eval w / P.reverse.eval w‖ ≤ E₀)
    {z : ℂ} (hz : ‖z‖ < R₀) (hzb : ∀ a ∈ P.roots, z ≠ a⁻¹) :
    ‖N.eval z / P.reverse.eval z‖ ≤
      E₀ * Real.exp ((P.roots.map fun a ↦ greenTerm R₀ z a⁻¹).sum) := by sorry

end SymBoolFunc
