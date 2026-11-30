-- Prove2me | Theorems.hex_f2.hex_b1.Thm_ExplicitCost_child_size
-- name    : ExplicitCost.child_size
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:04:47.512565+00:00
-- url     : https://prove2.me/theorems/f2b147fc-1f21-47b9-9f33-e9c9658bd6cc
-- title:
--   Explicit Cost: child size
-- statement:
--   The context of a call has size at most twice the size of what the solver holds and of the number
--   of patterns, plus the size of K^g, plus 2g, plus 6gP (twice the bound 3gP on L), plus 2B', plus 12.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/SolverCall.lean#L54-L77
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/SolverCall.lean#L54-L77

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

theorem ExplicitCost.child_size (hLL : LabelLengthIsL) (hBN : BothNetworks) (hS : Setting ρ c x₀ D) (Bound : Ctx → Prop) (hF : Fits x₀ a f) (hl : cLev a = l + 1) (a' : Ctx) (hC : (spec D c x₀ Bound).Child a f a') :
    size a' ≤ (2 * size (readyOf D x₀ a.1) + 2 * size (nPatterns (readyOf D x₀ a.1)) + size (Levels.Gen.K x₀ l ^ Levels.Gen.g x₀ l) + 2 * Levels.Gen.g x₀ l + 6 * (Levels.Gen.g x₀ l * (Levels.Gen.g x₀ l ^ 3 * cLam a)) + 2 * bitsOut (Levels.Gen.K x₀ l) (Levels.Gen.g x₀ l) (Levels.Gen.g x₀ l ^ 3 * cLam a) (bitsOne c (Levels.Gen.g x₀ l) (cLam a) (cB a)) + 12) := by sorry
