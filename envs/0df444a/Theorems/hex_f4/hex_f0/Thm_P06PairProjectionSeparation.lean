-- Prove2me | Theorems.hex_f4.hex_f0.Thm_P06PairProjectionSeparation
-- name    : P06PairProjectionSeparation
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:34:14.793265+00:00
-- url     : https://prove2.me/theorems/f4f01de0-e780-5e89-936d-61f9b2e57c8d
-- title:
--   Exponential visible CNF projection versus a linear-size IPS refutation on the selector tree
-- statement:
--   Let a binary OR tree cover all $k$ visible pairs, with a unit asserting its root and clauses requiring an active internal wire to send activity to at least one child. An active leaf requires both entries of its pair. The visible existential projection is exactly the existence of an 11 pair, so every CNF representing it without auxiliary variables needs at least $2^k$ clauses. After additionally forbidding each 11 pair, the augmented contradiction has an ordinary source-linear IPS over $\mathbb F_2$ using at most ten times the number of leaves in binary gates and total source degree at most $2h+2$, where $h$ is the tree height. The projection bound concerns the original subsystem, not the inconsistent augmentation.
-- source:
--   Selector tree projection and factored certificate, 12 December 2026. The CNF separation and source expression bounds are stated for the same tree.

import Definitions.hex_50.hex_74.Def_P06PairProjection

theorem P06PairProjectionSeparation : ∀ (k : Nat) (t : P06PairProjection.Tree k),
    (∀ i, i ∈ P06PairProjection.leaves t) →
    (∀ a b, P06PairProjection.projects t a b ↔ P06PairProjection.pairProjection k a b) ∧
    P06PairProjection.VisibleBound t ∧ P06PairProjection.Short t := by sorry
