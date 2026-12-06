-- Prove2me | Theorems.hex_3f.hex_0a.Thm_MW17_lemma_5_10_fullvis_without_threshold
-- name    : MW17.lemma_5_10_fullvis_without_threshold
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:27:28.982227+00:00
-- url     : https://prove2.me/theorems/3f0a7d1f-0992-4cc0-b059-8ebfcbb57ab3
-- title:
--   Lemma 5.10 (repaired, full-visibility form) from the three shape facts, without a width threshold
-- statement:
--   Throughout, `TTy Label` is the type of tile types over glue labels `Label`, $\mathcal S$ is a planar aTAM system with tile set $U$, $N$ the length parameter of the flipped L $\mathcal T_N$, $m\ge1$ the block scale and $R$ an $m$-block representation of $\mathcal S$-configurations as $\mathcal T_N$-tiles. Assume `ShapeFacts S N m` (producible tiles lie in the simulation zone, the seed lies in $[-m,2m)^2$, producible terminal assemblies occupy block $(N+1,10)$); no lower bound on $N$ is assumed. Let $P$ be an h-successful path whose visible glue on the line $\ell$ lies on side $s$, and let $(i,j)$ be a pair with the properties of Lemma 5.8 (`Lemma58Pair`). Then either
--
--   1. some path growing from the seed has a tile outside the simulation zone, or
--   2. for some $k\in\{i,j\}$ there is an enclosing branch $D$ at $k$ such that $E=P_{0..k}D_{0..|D|-2}$ is nowhere h-successful, $E$ has the same visible glue on $\ell$ as $P$, every h-successful continuation $P_{0..k}D_{0..a}R$ ($a\le|D|-2$) that turns $s$-wards from $P_{0..k}D$ either hides the glue at $k$ or has a lower visible glue on $\ell$ than $P$, and the glue at $k$ is visible in the whole grown path $P_{0..k}D$.
--
--   This is the per-path engine of the paper (Lemma 5.10, pump out of the zone or enclose), in the repaired form whose endpoint clause measures turns from the full branch, stated on the three shape facts instead of equivalent productions. The last clause (visibility in the full branch) is the extra output used by the Section 6 records.
--
--   **Formalization Note** The published node `MW17.lemma_5_10` is the same conclusion without the full-visibility clause under `EquivalentProductions` and $N\ge20(|U|+1)$; this node is the internal form consumed by `MW17.Final.shapeFacts_false_of_short_clearance`.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Lemma 5.10 and Theorem 5.11 (pp. 25-32), repaired as in the mission errata; tile 142ce52f3, Tile/MW17/Lemmas/F12Search.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

/-- The full-visibility search depends on the shape facts, independently of the width threshold. -/
theorem lemma_5_10_fullvis_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m
            (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (k + 1) ++ D) k := by sorry

end MW17
