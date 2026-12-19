-- Prove2me | Theorems.hex_f9.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_graphCheck_sound
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.graphCheck_sound
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T09:01:05.763589+00:00
-- url     : https://prove2.me/theorems/f907bcfd-20d4-5755-8231-221b1bcb1902
-- title:
--   Arithmetic graph checks imply real enclosures
-- statement:
--   The unchanged pinned graphCheck_sound theorem for arbitrary checked rational graph data. No closing comparison or slice theorem is included.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ArithmeticGraph.lean; Git blob 09f63b8c804a615d714ac966450f20611f25d3c0; source SHA-256 2de7fa0957f22732e23ef3d4c9d9485b00da264859fd0e6877da51451930a0d0; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact graphCheck_sound statement/proof;44 audited one-consumer source helpers remain private.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d8.hex_2d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_HalfPowerTrace
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_29.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingExponent
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Theorems.hex_f1.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalInterval_contains_mul
import Theorems.hex_22.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rootFence_sound
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.graphCheck_sound {I : List RatBounds} {x : List ℝ} {nodes : List Node}
    {guards : List NamedGuard} (hI : List.Forall₂ Contains I x) (h : graphCheck I nodes guards = true) :
    ∃ ys : List ℝ, evalGraph x nodes = some ys ∧
      List.Forall₂ (fun node y => Contains node.bounds y) nodes ys ∧
      ∀ g ∈ guards, ∃ y : ℝ, ys[g.node]? = some y ∧ guardHolds g.label y := by sorry
