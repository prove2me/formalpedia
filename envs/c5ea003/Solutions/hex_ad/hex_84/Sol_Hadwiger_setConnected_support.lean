-- Prove2me | solution 1 for Hadwiger.setConnected_support
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T04:27:08.182496+00:00
-- url     : https://prove2.me/submissions/00c75c06-5401-44be-9a28-af0d0f101a7a

-- Sol generated from Probability/HadwigerCore.lean
import Mathlib
import Definitions.hex_91.hex_86.Def_Probability_HadwigerCore
import Definitions.hex_2d.hex_1e.Def_Probability_MinorModel
import Definitions.hex_b5.hex_b9.Def_Probability_OrderFramework
/-
  The Graph-Minor Preorder: Composition of Branch-Set Models
  ==========================================================

  `MinorModel.lean` defined the graph-minor relation `IsMinor H G` through
  branch-set models and proved reflexivity plus "subgraph ⇒ minor"; its Lab
  Notes explicitly flagged **transitivity** — composing branch decompositions —
  as "the genuinely hard structural law … deliberately not claimed here".
  This file closes that gap, and in doing so builds the walk-level API for
  induced connectivity that the rest of the Hadwiger development rests on.

  Main results:

  * `Hadwiger.SetConnected`               : walk-based connectivity of a vertex
                                            set, with
    `Hadwiger.setConnected_iff_induce_connected` identifying it with
    `(G.induce S).Connected`.
  * `Hadwiger.walkMinor_iff_isMinor`      : the walk-based model is equivalent
                                            to the catalog's `IsMinorModel`.
  * `Hadwiger.setConnected_biUnion`       : a union of connected branch sets
                                            indexed by a connected set, glued by
                                            lifted edges, is connected.
  * `Hadwiger.isMinor_trans`              : **transitivity of the minor
                                            relation** — the graph-minor
                                            relation is a preorder.
  * `Hadwiger.isMinor_of_le_of_isMinor`,
    `Hadwiger.isMinor_mono_left`          : interaction with the subgraph order.

  -- !-- Lab Notes -- !--
  Hypothesis (Hypothesizer): transitivity of the branch-set minor relation is
    provable by *composition*: the branch set of `w` in the bottom graph is the
    union of the middle-graph branch sets over the middle-graph branch set of
    `w`.  The only hard point is connectivity of that union.
  Experiment (Experimenter): the subtype-valued `(G.induce S).Connected` is
    awkward for gluing, so we first introduced the walk-level predicate
    `SetConnected` (every two members joined by a walk staying inside `S`) and
    proved it equivalent to the induced-subgraph formulation using Mathlib's
    `Walk.induce` / `Walk.map_induce`.
  Analysis (Analyst): with `SetConnected` in hand the gluing lemma is a clean
    induction along a walk of the middle graph: each step `x → y` inside the
    branch set is realised by a lifted edge between `c x` and `c y`, and the two
    endpoints are joined inside `c x` resp. `c y` by connectivity.
  Critique (Critic): disjointness of the composed branch sets needs the *middle*
    disjointness only through "different indices ⇒ disjoint bottom sets", which
    is exactly where injectivity of a branch decomposition hides; the proof is
    recorded in `composeModel` and uses no extra hypotheses.
  Synthesis (PI): `IsMinor` is now known to be a genuine preorder, so
    `MinorClosed` classes in the abstract `OrderFramework` may legitimately be
    read as minor-closed classes of graphs.
  -- !-- Lab Notes -- !--
-/

open Hadwiger

open SimpleGraph

variable {U V W : Type*} {G : SimpleGraph V}

/-! ### Walk-level connectivity of a vertex set -/








/-! ### Walk-based minor models -/





/-! ### Gluing connected sets along a walk -/



/-! ### Transitivity -/



/-! ### Passing between a graph and its induced subgraphs -/



/-! ### Interaction with the subgraph order -/





open Hadwiger in
theorem solution{x y : V} (p : G.Walk x y) :
    SetConnected G {z | z ∈ p.support} := by
  classical
  refine ⟨⟨x, by simp⟩, ?_⟩
  intro a ha b hb
  refine ⟨(p.takeUntil a ha).reverse.append (p.takeUntil b hb), ?_⟩
  intro z hz
  simp only [Walk.support_append, List.mem_append] at hz
  rcases hz with h | h
  · rw [Walk.support_reverse, List.mem_reverse] at h
    exact p.support_takeUntil_subset ha h
  · exact p.support_takeUntil_subset hb (List.mem_of_mem_tail h)
