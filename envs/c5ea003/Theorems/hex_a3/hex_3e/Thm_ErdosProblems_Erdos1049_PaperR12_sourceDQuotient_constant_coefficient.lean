-- Prove2me | Theorems.hex_a3.hex_3e.Thm_ErdosProblems_Erdos1049_PaperR12_sourceDQuotient_constant_coefficient
-- name    : ErdosProblems.Erdos1049.PaperR12.sourceDQuotient_constant_coefficient
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T21:10:55.582991+00:00
-- url     : https://prove2.me/theorems/a33e9e3e-f9d2-4877-be3a-40d5533344ef
-- title:
--   Source dquotient constant coefficient
-- statement:
--   For positive j, the quotient sourceDQuotient(n,j) has constant coefficient one.
-- source:
--   Pinned Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/c93c2e4dd86a2e317e0cb650ea244fee1afd59c2/ErdosProblems/Erdos1049/SourceBInitialR12.lean#L32-L47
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
import Definitions.hex_c1.hex_04.Def_ErdosProblems_Erdos1049_SourceBMonomialR12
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

namespace PaperR11
end PaperR11

/-!
# Exact initial coefficient of the actual B numerator


The numerator is divisible by X^M but not X^(M+1): at every n>=1 its
coefficient at M is exactly 1. This is proved by isolating the actual j=n,
s=0 channel. No finite reconstruction or initial-order hypothesis is used.
-/
open Polynomial PaperR11
open scoped BigOperators

open ErdosProblems.Erdos1049.PaperR12

open ErdosProblems.Erdos1049.PaperR11

theorem ErdosProblems.Erdos1049.PaperR12.sourceDQuotient_constant_coefficient (n j : ℕ) (hj : 0 < j) :
    (sourceDQuotient n j).coeff 0 = 1 := by sorry
