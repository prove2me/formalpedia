-- Prove2me | Theorems.hex_fa.hex_93.Thm_Groundwork_Sparsify_round_iterate_of_le
-- name    : Groundwork.Sparsify.round_iterate_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:39:13.312196+00:00
-- url     : https://prove2.me/theorems/fa935c5d-c4d8-475d-af77-76c038b1d477
-- title:
--   Sparsify: round iterate of le
-- statement:
--   After at least 2·(number of leaves) − 1 rounds from [s] the stack is empty and all leaves are
--   listed.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SparsifyTree.lean#L84-L89
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SparsifyTree.lean#L84-L89

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Function.Iterate
import Definitions.hex_70.hex_17.Def_StepMachines_Math_SparsifyTree
set_option autoImplicit false
section
open Groundwork Groundwork.Sparsify
open Finset
variable {σ : Type*} (step : σ → Option (σ × σ))

theorem Groundwork.Sparsify.round_iterate_of_le (k : ℕ) (s : σ) (hk : ∀ x ∈ leaves step k s, step x = none) (R : ℕ)
    (hR : 2 * (leaves step k s).length - 1 ≤ R) :
    (round step)^[R] ([s], []) = ([], (leaves step k s).reverse) := by sorry
