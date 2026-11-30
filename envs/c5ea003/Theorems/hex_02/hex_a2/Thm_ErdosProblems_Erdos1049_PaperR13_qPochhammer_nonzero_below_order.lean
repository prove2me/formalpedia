-- Prove2me | Theorems.hex_02.hex_a2.Thm_ErdosProblems_Erdos1049_PaperR13_qPochhammer_nonzero_below_order
-- name    : ErdosProblems.Erdos1049.PaperR13.qPochhammer_nonzero_below_order
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T22:07:21.564185+00:00
-- url     : https://prove2.me/theorems/02a22c4e-f45f-4be5-bd4c-cffe2069d13d
-- title:
--   Q pochhammer nonzero below order
-- statement:
--   If q^j≠1 for every 0<j<ell, then the finite product (q;q)_a is nonzero for every a<ell; no q^ell=1 premise is needed.
-- source:
--   Pinned Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/c93c2e4dd86a2e317e0cb650ea244fee1afd59c2/ErdosProblems/Erdos1049/RootUnityLocalCancellationR13.lean#L94-L106
--   Paper exposition and prior-art bibliography: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/1049/erdos-1049-rational-base-lambert.tex#L1252-L1257
--   Correspondence: Erdős #1049 formal source; the rational-base Lambert-series method follows Zudilin, without a novelty or universal rational-base claim.

import Definitions.hex_78.hex_b1.Def_ErdosProblems_Erdos1049_QBinomialUnitIdentity
import Definitions.hex_a9.hex_c2.Def_ErdosProblems_Erdos1049_ZudilinConeArithmetic
import Definitions.hex_61.hex_02.Def_ErdosProblems_Erdos1049_PaperOmegaIndicatorR7
import Definitions.hex_6c.hex_62.Def_ErdosProblems_Erdos1049_SourcePolynomialR11
import Definitions.hex_26.hex_9a.Def_ErdosProblems_Erdos1049_SourceBClearingR12
import Definitions.hex_7f.hex_a9.Def_ErdosProblems_Erdos1049_GaussianDegreeR12
import Definitions.hex_ee.hex_26.Def_ErdosProblems_Erdos1049_SourceFiniteTransformR12
import Definitions.hex_98.hex_8f.Def_ErdosProblems_Erdos1049_SourceHomogeneousR12
import Definitions.hex_2e.hex_c5.Def_ErdosProblems_Erdos1049_RootUnityLocalCancellationR13
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Coprime
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

open ErdosProblems
open ErdosProblems.Erdos1049
open ErdosProblems.Erdos1049.PaperR13
open Finset
open scoped BigOperators
variable {K : Type*} [Field K]

open ErdosProblems.Erdos1049.PaperR13

theorem ErdosProblems.Erdos1049.PaperR13.qPochhammer_nonzero_below_order (q : K) {ell : ℕ}
    (hprimitive : ∀ j : ℕ, 0 < j → j < ell → q ^ j ≠ 1) :
    ∀ a : ℕ, a < ell → qPochhammer q q a ≠ 0 := by sorry
