-- Prove2me | Theorems.hex_f6.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_mul_of_pos
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.powerGradient_mul_of_pos
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T08:53:52.947318+00:00
-- url     : https://prove2.me/theorems/f6bdf9d0-75bd-5db4-b3f8-a248a7b06ccc
-- title:
--   powerGradient_mul_of_pos
-- statement:
--   The unchanged pinned lemma HlawkaSchatten.powerGradient_mul_of_pos. All unexported source helpers remain private.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/ScalarBregman.lean; Git blob 54472deb33bf015e988f7fe1920ec72de1d183cf; source SHA-256 eb7eaebf1c9452ebfba9cc41389cbfc3ca9db5c716809031cd7895d979db3e6a; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact source statement and contracted private source helpers; only namespace/import/public-name qualification.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

open HlawkaDiagonal_v1.HlawkaSchatten
open Filter
open scoped Topology

/-- The normalized power gradient has degree `p - 1`. -/
theorem HlawkaDiagonal_v1.HlawkaSchatten.powerGradient_mul_of_pos (p x : ℝ) {c : ℝ} (hc : 0 < c) :
    _root_.HlawkaSchatten.powerGradient p (c * x) = c ^ (p - 1) * _root_.HlawkaSchatten.powerGradient p x := by sorry
