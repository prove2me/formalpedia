-- Prove2me | Theorems.hex_de.hex_20.Thm_ChenCapacityTerminals_Exact_Guide_final_part_charges
-- name    : ChenCapacityTerminals.Exact.Guide.final_part_charges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:10:44.764163+00:00
-- url     : https://prove2.me/theorems/de20f213-c7f9-566a-85c5-c982a69bbd1f
-- title:
--   Section 2.3: final witnesses send $>\tau$ into their part; charges of distinct parts are disjoint
-- statement:
--   These are two facts about the final condensation in Section 2.3 (charging entries of a guide tree).
--
--   Let $c(u,v)\ge0$ be the arc weights and let the final parts be pairwise disjoint vertex sets. For each nonsource part $Q$ a witness $\mathrm{wit}(Q)$ of its chosen incoming edge is given. Then:
--
--   1. if the witness sends more than $\tau$ into a constituent $A\subseteq Q$, it sends more than $\tau$ into $Q$:
--   $$\tau<\sum_{v\in A}c(\mathrm{wit}(Q),v)\ \Longrightarrow\ \tau<\sum_{v\in Q}c(\mathrm{wit}(Q),v);$$
--   2. for distinct final parts $Q\ne Q'$, the charged arc sets $\{(\mathrm{wit}(Q),v):v\in Q\}$ and $\{(\mathrm{wit}(Q'),v):v\in Q'\}$ are disjoint. The head of an arc determines its unique target part.
--
--   In the paper: "In the final condensation choose one incoming edge for each nonsource part $Q$. A witness $u$ for that edge sent more than $\tau$ to a constituent of $Q$, and hence sends more than $\tau$ to $Q$." and, in the proof of Lemma 2.3, "Across distinct final parts, the head determines a unique target part."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3: 'A witness u for that edge sent more than τ to a constituent of Q, and hence sends more than τ to Q' and proof of Lemma 2.3: 'Across distinct final parts, the head determines a unique target part.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

open Finset in
theorem final_part_charges {V : Type} [DecidableEq V] (c : V → V → ℝ) (hc : ∀ u v, 0 ≤ c u v) (τ : ℝ)
    (parts : Finset (Finset V)) (hdisj : (parts : Set (Finset V)).PairwiseDisjoint id)
    (wit : Finset V → V) :
    -- a witness sending more than τ into a constituent A ⊆ Q sends more than τ into Q
    (∀ Q A : Finset V, A ⊆ Q → τ < A.sum (fun v => c (wit Q) v) →
      τ < Q.sum (fun v => c (wit Q) v)) ∧
    -- the charged arcs (wit Q, v), v ∈ Q, of distinct final parts are disjoint:
    -- the head determines the unique target part
    (∀ Q ∈ parts, ∀ Q' ∈ parts, Q ≠ Q' →
      Disjoint (Q.image fun v => (wit Q, v)) (Q'.image fun v => (wit Q', v))) := by sorry

end ChenCapacityTerminals.Exact.Guide
