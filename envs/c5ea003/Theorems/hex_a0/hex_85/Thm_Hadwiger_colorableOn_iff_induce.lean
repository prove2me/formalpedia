-- Prove2me | Theorems.hex_a0.hex_85.Thm_Hadwiger_colorableOn_iff_induce
-- name    : Hadwiger.colorableOn_iff_induce
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-17T14:00:11.576553+00:00
-- url     : https://prove2.me/theorems/a085f000-e202-454a-973c-e9a4055321e0
-- title:
--   Colourability of a vertex subset is colourability of the induced subgraph
-- statement:
--   Colourability of a vertex subset is colourability of the induced subgraph
--   (as soon as at least one colour is available).
--
--   ```lean
--   theorem Hadwiger.colorableOn_iff_induce[Fintype V] [DecidableEq V] {S : Finset V} (hk : 0 < k) :
--       ColorableOn G S k ↔ (G.induce (↑S : Set V)).Colorable k := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/HadwigerCriticalEquiv.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/HadwigerCriticalEquiv.lean#L38

-- Thm stub generated from Probability/HadwigerCriticalEquiv.lean
import Mathlib
import Definitions.hex_b9.hex_bc.Def_Probability_HadwigerCritical
import Definitions.hex_9a.hex_92.Def_Probability_HadwigerCriticalEquiv
/-
  # Hadwiger's conjecture is equivalent to its vertex-critical fragment

  This file settles the vertex-critical form of Conjecture 4 of
  `FUTURE_DIRECTIONS.md`: Hadwiger's conjecture for a parameter `k` need only be
  checked on *vertex-critical* graphs, i.e. graphs that are not `k`-colourable
  but become `k`-colourable after the deletion of any single vertex.

      `HadwigerProperty k ↔ HadwigerCriticalProperty k`   (`hadwigerProperty_iff_critical`)

  The `←` direction is the substantial one: a minimal non-`k`-colourable vertex
  subset (`exists_critical_subset`, from `HadwigerCritical.lean`) induces a
  vertex-critical subgraph, and a `K_{k+1}` minor of an induced subgraph is a
  `K_{k+1}` minor of the ambient graph (`isMinor_of_isMinor_induce`).

  The bridge between the ambient-colouring predicate `ColorableOn` and
  colourability of the induced subgraph is `colorableOn_iff_induce`, valid as
  soon as one colour is available; the degenerate parameter `k = 0` is covered by
  the already-proved `hadwiger_zero`.

  -- !-- Lab Notes -- !--
  * No graph isomorphism is needed to see that deleting a vertex from an induced
    subgraph is again an induced subgraph: a colouring of `G.induce ↑(S.erase x)`
    can be *restricted* along the two coercions, which is what
    `colorable_induce_compl_of_colorableOn_erase` does.
  * The equivalence makes "minimal counterexample" arguments available inside the
    formal development: any counterexample to `HadwigerProperty k` yields a
    vertex-critical one.
-/

open Hadwiger

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

theorem Hadwiger.colorableOn_iff_induce[Fintype V] [DecidableEq V] {S : Finset V} (hk : 0 < k) :
    ColorableOn G S k ↔ (G.induce (↑S : Set V)).Colorable k := by sorry
