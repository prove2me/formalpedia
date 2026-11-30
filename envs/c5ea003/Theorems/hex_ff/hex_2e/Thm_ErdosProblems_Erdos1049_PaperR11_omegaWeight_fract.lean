-- Prove2me | Theorems.hex_ff.hex_2e.Thm_ErdosProblems_Erdos1049_PaperR11_omegaWeight_fract
-- name    : ErdosProblems.Erdos1049.PaperR11.omegaWeight_fract
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T18:37:14.921503+00:00
-- url     : https://prove2.me/theorems/ff2ea469-37bb-4f97-bb12-d2dbe1d4487a
-- title:
--   Omega weight fract
-- statement:
--   For every real x, the source weight at the fractional part of x equals the source weight at x.
-- source:
--   Pinned Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/c93c2e4dd86a2e317e0cb650ea244fee1afd59c2/ErdosProblems/Erdos1049/SourcePolynomialR11.lean#L100-L114
--   Paper exposition and prior-art bibliography: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/1049/erdos-1049-rational-base-lambert.tex#L1252-L1257
--   Correspondence: Erdős #1049 formal source; the rational-base Lambert-series method follows Zudilin, without a novelty or universal rational-base claim.

import Definitions.hex_78.hex_b1.Def_ErdosProblems_Erdos1049_QBinomialUnitIdentity
import Definitions.hex_a9.hex_c2.Def_ErdosProblems_Erdos1049_ZudilinConeArithmetic
import Definitions.hex_61.hex_02.Def_ErdosProblems_Erdos1049_PaperOmegaIndicatorR7
import Definitions.hex_6c.hex_62.Def_ErdosProblems_Erdos1049_SourcePolynomialR11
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

/-!
# Actual finite 2004 A coefficient and its normalisation


The reindexing k = 14*n+1+s makes every exponent nonnegative. In particular
A is an actual integral polynomial, not a postulated source package.
This module proves the A-channel inclusion for every n, including n=0.
It does not assert the missing B-channel cancellation or the analytic source
identity. Those obligations are recorded separately, not hidden in a premise.
-/
open Polynomial
open scoped BigOperators

open ErdosProblems.Erdos1049.PaperR11

theorem ErdosProblems.Erdos1049.PaperR11.omegaWeight_fract (x : ℝ) :
    PaperR7.omegaWeight (Int.fract x) = PaperR7.omegaWeight x := by sorry
