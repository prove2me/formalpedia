-- Prove2me | Theorems.hex_f2.hex_9e.Thm_SparsificationLemma_node_facts
-- name    : SparsificationLemma.node_facts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:53:45.836339+00:00
-- url     : https://prove2.me/theorems/f29ef66c-219d-47fa-bee7-bc5f1593da82
-- title:
--   Sparsification Lemma: node facts
-- statement:
--   At every node of the tree of a k-CNF ψ on n variables, for thresholds with `ThrC`: the formula
--   is in normal form, none of its clauses contains another, it is a k-CNF on n variables, and it has at
--   most as many clauses as ψ;
--   every side clause has one literal, on a variable below n; and the side list, as a list, has at most
--   k·(k−1)·n/τ clauses: only a step to a second child lengthens it, by at most k clauses, and a path
--   has at most (k−1)·n/τ such steps.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Nodes.lean#L85-L127
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Nodes.lean#L85-L127

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7a.hex_6a.Def_SparsificationLemma_StepSparsifyDefs
import Definitions.hex_8f.hex_91.Def_SparsificationLemma_Iface
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_95.hex_51.Def_SparsificationLemma_Nodes
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK

theorem SparsificationLemma.node_facts {k τ n : ℕ} {θ β : ℕ → ℕ} {ψ : PFml} (hT : ThrC k τ θ β) (hψ : IsKCNF k n ψ) (D : ℕ) :
    ∀ x ∈ nodesOf (stepC θ k) D (root ψ), NF x.1 ∧ Reduced (toFin x.1) ∧ IsKCNF k n x.1 ∧ x.1.length ≤ ψ.length ∧ (∀ C ∈ x.2, ∃ l, C = [l] ∧ l.1 < n) ∧
      x.2.length * τ ≤ k * ((k - 1) * n) := by sorry
