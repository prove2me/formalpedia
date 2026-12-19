-- Prove2me | Theorems.hex_f9.hex_34.Thm_compact_totally_disconnected_plane_subset_arc
-- name    : compact_totally_disconnected_plane_subset_arc
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T14:16:53.99489+00:00
-- url     : https://prove2.me/theorems/f93437b1-8e97-563c-bae3-27a97c61e875
-- title:
--   Compact totally disconnected planar sets lie on an arc
-- statement:
--   Every compact totally disconnected subset of the Euclidean plane is contained in the image of a topological embedding of [0,1] (an arc).
-- source:
--   child lemma of Moise.totally_disconnected_compact_plane_tame

import Mathlib

theorem compact_totally_disconnected_plane_subset_arc
    (X : Set (EuclideanSpace ℝ (Fin 2)))
    (hcomp : IsCompact X) (hdisc : IsTotallyDisconnected X) :
    ∃ f : unitInterval → EuclideanSpace ℝ (Fin 2), Topology.IsEmbedding f ∧ X ⊆ Set.range f := by sorry
