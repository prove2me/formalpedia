-- Prove2me | Theorems.hex_fd.hex_bc.Thm_SymBoolFunc_geometric_tails_local
-- name    : SymBoolFunc.geometric_tails_local
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:34.395697+00:00
-- url     : https://prove2.me/theorems/fdbcef12-ccef-5fdb-bdeb-bed258e0fd49
-- title:
--   Lemma 9.1 (Geometric tails), local bound on a complex disk
-- statement:
--   For $q\in\mathbb R$ and an integer $m\ge0$, $\psi_{m,q}$ is the geometric-tail polynomial of Section 9.2,
--   $$\psi_{m,q}(j)=\sum_{a=0}^{m}(-1)^a\binom ma q^{m-a}(1-q)^a\binom{j-1}a,\qquad \binom{j-1}a=\frac{(j-1)^{\underline a}}{a!},$$
--   regarded as a complex polynomial in $j$.
--
--   Let $m\ge1$, $0<q<1$, put $g=1-q$, and let $V_0\ge1$. Then for every complex $j$ with $|j|\le V_0$,
--   $$\bigl|\psi_{m,q}(j)\bigr|\;\le\;\Bigl[16\Bigl(1+\frac{g\,V_0}{m}\Bigr)\Bigr]^{m}.$$
--
--   This is the second (local) estimate of Lemma 9.1. It bounds the endpoint test $f(x)=\psi((x-u)/2)$ on the disk $|x|\le16u$ in (9.4), and is used again in the long-agreement part of the proof of the main theorem.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.2, Lemma 9.1 (lem:geometric-tails), second estimate. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/GeometricTails.lean#L315-L411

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
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

theorem geometric_tails_local {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {V₀ : ℝ} (hV : 1 ≤ V₀) {j : ℂ} (hj : ‖j‖ ≤ V₀) :
    ‖(geomTailPoly m q).eval j‖ ≤ (16 * (1 + (1 - q) * V₀ / m)) ^ m := by sorry

end SymBoolFunc
