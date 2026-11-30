-- Prove2me | Theorems.hex_bf.hex_9d.Thm_ErdosProblems_Erdos1049_PaperR13_actual_B_without_monomial_degree_and_leadingCoeff
-- name    : ErdosProblems.Erdos1049.PaperR13.actual_B_without_monomial_degree_and_leadingCoeff
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T21:40:57.405856+00:00
-- url     : https://prove2.me/theorems/bf9d73c0-62c4-4ce1-bea8-8b6af45c98a6
-- title:
--   Actual b without monomial degree and leading coeff
-- statement:
--   For n≥1, removing X^M from cleared B subtracts M from its exact top degree and preserves leading coefficient (−1)^(13n).
-- source:
--   Pinned Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/c93c2e4dd86a2e317e0cb650ea244fee1afd59c2/ErdosProblems/Erdos1049/SourceBTopDegreeR13.lean#L261-L276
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
import Definitions.hex_00.hex_c3.Def_ErdosProblems_Erdos1049_SourceBTopDegreeR13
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

namespace PaperR12
end PaperR12

/-!
# Exact top degree of the literal cleared B numerator



The unique leading term is the unshifted pair (s,l)=(13*n,1).
This is a finite polynomial proof: neither A*F-B=H nor Omega divisibility
is an assumption. The canonical monic quotient V is defined even before
its remainder is known to vanish; its degree is not misrepresented as
proof that this remainder vanishes.
-/
open Polynomial PaperR11 PaperR12
open scoped BigOperators

open ErdosProblems.Erdos1049.PaperR13

open ErdosProblems.Erdos1049.PaperR11
open ErdosProblems.Erdos1049.PaperR12

theorem ErdosProblems.Erdos1049.PaperR13.actual_B_without_monomial_degree_and_leadingCoeff (n : ℕ) (hn : 1 ≤ n) :
    (sourceBWithoutMonomial n).natDegree = sourceClearedBTop n - sourceM n ∧
    (sourceBWithoutMonomial n).leadingCoeff = (-1 : ℤ) ^ (13 * n) := by sorry
