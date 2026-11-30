-- Prove2me | Theorems.hex_e9.hex_99.Thm_ChenCapacityTerminals_Exact_Oracle_joint_cut_projection
-- name    : ChenCapacityTerminals.Exact.Oracle.joint_cut_projection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:09:06.359779+00:00
-- url     : https://prove2.me/theorems/e999b645-fb0f-521e-b2fb-9622ab05a767
-- title:
--   Section 4.1: a minimum joint cut of packed components projects to a minimum cut in each
-- statement:
--   This is the projection property of packed oracle calls in Section 4.1.
--
--   A block of queries is packed into one network. Its component networks get disjoint copies of all their vertices and arcs, and only the sources are identified with one another, and likewise the sinks. A feasible joint cut is then a tuple $x=(x_i)_{i\in I}$ of component cuts, and its value is the sum of the component values $f_i(x_i)$. Then
--   $$x\ \text{minimizes}\ \sum_{i\in I}f_i(x_i)\quad\Longleftrightarrow\quad x_i\ \text{minimizes}\ f_i\ \text{for every}\ i\in I .$$
--
--   In particular, every minimum-cut partition of the packed network projects to an individual minimum cut in every component, including tied components. A maximum-flow oracle that returns a flow therefore yields valid answers for every query in the block.
--
--   In the paper: "A feasible joint cut is a tuple of component cuts and its value is their sum. Consequently every minimum-cut partition projects to an individual minimum cut in every component, including tied components."
--
--   **Formalization Note.** The component cut spaces $C_i$ are arbitrary types and the values $f_i:C_i\to\mathbb R$ are arbitrary. The tuple structure of the joint cuts is the dependent function type $\prod_iC_i$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, third paragraph: 'A feasible joint cut is a tuple of component cuts and its value is their sum. Consequently every minimum-cut partition projects to an individual minimum cut in every component, including tied components.'

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Oracle

theorem joint_cut_projection {ι : Type} [Fintype ι] [DecidableEq ι] (C : ι → Type) (f : (i : ι) → C i → ℝ)
    (x : (i : ι) → C i) :
    -- x is a minimum joint cut (its value is the sum of component values) iff
    -- every component of x is a minimum cut of its own component network
    (∀ y : (i : ι) → C i, (∑ i, f i (x i)) ≤ ∑ i, f i (y i)) ↔
      ∀ (i : ι) (z : C i), f i (x i) ≤ f i z := by sorry

end ChenCapacityTerminals.Exact.Oracle
