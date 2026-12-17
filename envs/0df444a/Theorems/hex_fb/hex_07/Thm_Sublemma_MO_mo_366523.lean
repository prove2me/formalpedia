-- Prove2me | Theorems.hex_fb.hex_07.Thm_Sublemma_MO_mo_366523
-- name    : Sublemma.MO.mo_366523
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:41.173485+00:00
-- url     : https://prove2.me/theorems/fb07e6be-53f4-5c20-8c33-d1353f2f1fd0
-- title:
--   The natural numbers with the cofinite topology and their countable power
-- statement:
--   # The natural numbers with the cofinite topology and their countable power
--
--   Source: https://mathoverflow.net/questions/366523
--   Credit: @yhay81
--
--   Let `ω_cf` be `ω = {0, 1, 2, ...}` with the cofinite topology, whose open sets are `∅` and the
--   sets with finite complement. The question says that it is easy to see that `ω_cf` is
--   second-countable, compact and connected, and that so is its countable power `ω_cf^ω`. That
--   claim is stated here, with `ω_cf` as Mathlib's `CofiniteTopology ℕ` and `ω_cf^ω` as the
--   product space `ℕ → CofiniteTopology ℕ`.
--
--   Not stated here: the question's problem, whether every metrizable (or Hausdorff) subspace of
--   `ω_cf^ω` is hereditarily disconnected, totally disconnected or zero-dimensional, which is left
--   open there.
-- source:
--   https://mathoverflow.net/questions/366523

import Mathlib.Topology.Constructions
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_366523 :
    (SecondCountableTopology (CofiniteTopology ℕ) ∧ CompactSpace (CofiniteTopology ℕ) ∧
        ConnectedSpace (CofiniteTopology ℕ)) ∧
      (SecondCountableTopology (ℕ → CofiniteTopology ℕ) ∧
        CompactSpace (ℕ → CofiniteTopology ℕ) ∧ ConnectedSpace (ℕ → CofiniteTopology ℕ)) := by sorry
end Sublemma.MO
