-- Prove2me | Theorems.hex_de.hex_2b.Thm_ExplicitCost_child_eq
-- name    : ExplicitCost.child_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:03:42.640181+00:00
-- url     : https://prove2.me/theorems/de2bbbb3-0bf7-4e18-872a-afe8dd14bc03
-- title:
--   Explicit Cost: child eq
-- statement:
--   The context of the call for the pattern y and the grouping x.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/SolverCall.lean#L30-L45
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/SolverCall.lean#L30-L45

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_62.hex_6e.Def_CountedRecursion_SolverPattern
import Mathlib.Tactic
import Definitions.hex_22.hex_c9.Def_CountedRecursion_SolverCall
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
variable {ρ : ℝ} {c x₀ l y : ℕ} {D : PiecesCounted.Data} {a : Ctx} {f : TableQuery → Option Ans}

theorem ExplicitCost.child_eq (hLL : LabelLengthIsL) (hBN : BothNetworks) (hS : Setting ρ c x₀ D) (hF : Fits x₀ a f) (hl : cLev a = l + 1) (hy : y < nPatterns (readyOf D x₀ a.1)) (x : ℕ) :
    child ((readyOf D x₀ a.1, y), callOf (searchInput c (readyOf D x₀ a.1, y), x)) =
      ((unary l, unary (labelLength (searchInput c (readyOf D x₀ a.1, y))), unary (bitsOut (Levels.Gen.K x₀ l) (Levels.Gen.g x₀ l) (Levels.Gen.g x₀ l ^ 3 * cLam a) (bitsOne c (Levels.Gen.g x₀ l) (cLam a) (cB a)))), some (mkParent D (Levels.Gen.K x₀ l) (Levels.Gen.g x₀ l) (cLam a) (cB a) (direction (readyOf D x₀ a.1, y)) y x)) := by sorry
