-- Prove2me | Theorems.hex_e6.hex_9e.Thm_VertexSplitting_exists_singleSplit_factor
-- name    : VertexSplitting.exists_singleSplit_factor
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T00:28:30.161846+00:00
-- url     : https://prove2.me/theorems/e69ecb62-2fcf-4a3f-aeac-0533251db691
-- title:
--   One step of the factorization.
-- statement:
--   **One step of the factorization.**  If two distinct vertices `w₀ ≠ w₁` of `H` are copies of
--   the same vertex `v = f w₀` of `G`, then the splitting `f` factors through one explicit single
--   split of `v`: `G` splits into `singleSplit G v A B`, of which `H` is again a splitting, via a
--   map `g` whose fibre over the newly created vertex is exactly `{w₀}` (so the new vertex is never
--   split again — the step is shallow).  If `f` is projection-exclusive, then `A` and `B` are
--   disjoint (the step is exclusive) and `g` is again projection-exclusive.
--
--   ```lean
--   theorem VertexSplitting.exists_singleSplit_factor{G : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
--       (h : IsSplit G H f) (w₀ w₁ : W) (hne : w₀ ≠ w₁) (heq : f w₁ = f w₀) :
--       ∃ (A B : Set V) (g : W → V ⊕ Unit),
--         IsSplit G (singleSplit G (f w₀) A B) (splitMap (f w₀)) ∧
--         IsSplit (singleSplit G (f w₀) A B) H g ∧
--         f = splitMap (f w₀) ∘ g ∧
--         (∀ x, g x = Sum.inr () ↔ x = w₀) ∧
--         (IsProjExclusive H f → ∀ u ∈ A, u ∉ B) ∧
--         (IsProjExclusive H f → IsProjExclusive H g) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Bridges/VertexSplitting.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Bridges/VertexSplitting.lean#L550

-- Thm stub generated from Bridges/VertexSplitting.lean
import Mathlib
import Definitions.hex_ab.hex_a9.Def_Bridges_VertexSplitting
/-
Copyright (c) 2025 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Vertex Splitting: a formal model, and universal splitting constructions

Motivated by the paper *Hardness of Vertex Splitting: Cographs, Chordal Graphs, and Beyond*,
this file develops a formal, type-theoretic model of the **vertex splitting** operation on
simple graphs and proves structural results about it.

## The model

A single *vertex split* replaces a vertex `v` of a graph `G` by two nonadjacent vertices whose
neighbourhoods together cover `N(v)`.  Iterating splits, a graph `H` on a vertex type `W` is
obtainable from `G` on `V` exactly when there is a *splitting map* `f : W → V` such that

* `f` is surjective (no vertex disappears),
* every fibre `f⁻¹(u)` is an independent set of `H` (the copies of a vertex are nonadjacent),
* `f` maps edges of `H` to edges of `G` (no new adjacencies appear), and
* every edge of `G` is covered by an edge of `H` (the copies' neighbourhoods cover `N(u)`).

This is captured by `VertexSplitting.IsSplit`.  We justify the model by exhibiting the
one-step split explicitly (`VertexSplitting.singleSplit`, `VertexSplitting.isSplit_singleSplit`)
and showing that the relation is reflexive and transitive.

## Main results

* `VertexSplitting.IsSplit.comp`: splitting maps compose (splits can be iterated).
* `VertexSplitting.IsSplit.card_le`: splitting never decreases the number of vertices.
* `VertexSplitting.IsSplit.card_edgeFinset_le`: splitting never decreases the number of edges.
* `VertexSplitting.IsSplit.adj_iff_of_injective`: a splitting map that adds no vertex is an
  isomorphism, i.e. zero splits change nothing.
* `VertexSplitting.isSplit_singleSplit`: the explicit one-step split is a splitting map.
* `VertexSplitting.isSplit_matchingGraph`: splitting each vertex `v` into `deg v` copies turns
  any graph without isolated vertices into a perfect matching, using `2|E| - |V|` splits, and
  this splitting is *exclusive*.
* `VertexSplitting.isCograph_matchingGraph`, `isChordal_matchingGraph`,
  `hasUnitIntervalRep_matchingGraph`: the resulting graph is a cograph (`P₄`-free), chordal,
  and a unit interval graph.
* `VertexSplitting.isPtFree_matchingGraph`: the result is moreover `P_t`-free for every
  `t ≥ 3`, covering the whole `P_t`-free hierarchy considered in the paper.
* `VertexSplitting.two_mul_card_edgeFinset_le_of_split_matching`: `2|E| - |V|` splits are also
  *necessary* whenever the target has maximum degree at most one, so the construction is exact.
* `VertexSplitting.card_lt_of_split_cograph`, `card_lt_of_split_chordal`: a graph that is not
  already a cograph (resp. chordal) needs at least one split, since a splitting map that adds
  no vertex is an isomorphism.
* `VertexSplitting.exists_split_cograph_chordal_unitInterval`: the resulting universal upper
  bound `2|E| - |V|` on the splitting number for all these target classes.
* `VertexSplitting.exists_singleSplit_factor` and `VertexSplitting.SplitChain.of_isSplit`:
  every splitting map between finite graphs factors as a chain of explicit *single* splits,
  and the chain can always be taken **shallow** (a newly created vertex is never split again);
  if the splitting is exclusive (`IsProjExclusive`) then every single split in the chain is
  exclusive as well.
* `VertexSplitting.splitChain_matchingGraph`: in particular the universal `2|E| - |V|`
  splitting is realized by a shallow, exclusive chain of single splits.
* `VertexSplitting.not_hasInducedClaw_of_unitIntervalRep`: unit interval graphs are claw-free,
  whence `VertexSplitting.card_lt_of_split_unitInterval`: a graph with an induced claw needs
  at least one split to become a unit interval graph (`starK13` is an explicit witness).
-/


open VertexSplitting

open SimpleGraph Finset

variable {V W X : Type*}

/-! ## The splitting relation -/





/-! ## Basic invariants -/




/-! ## The one-step split -/







/-! ## Target graph classes -/








/-! ## `P_t`-freeness -/





/-! ## Transfer of forbidden structures along injective splitting maps -/





/-! ## The universal splitting: turning any graph into a perfect matching -/

variable (G : SimpleGraph V)


variable {G}








/-! ## Optimality of the universal splitting among matching targets -/




/-! ## The universal upper bound on splitting numbers -/


/-! ## Factorization of a splitting into single, shallow splits

The paper distinguishes general splittings from *shallow* ones (no newly created vertex is
split again) and from *exclusive* ones (the copies of a split vertex get disjoint
neighbourhoods).  In this section we show that the abstract model `IsSplit` loses nothing:
every splitting map factors as a chain of explicit single splits (`singleSplit`), and this
chain can always be chosen **shallow**; moreover if the splitting is exclusive (in the
projected sense below) then every single split in the chain is exclusive as well. -/




universe u

theorem VertexSplitting.exists_singleSplit_factor{G : SimpleGraph V} {H : SimpleGraph W} {f : W → V}
    (h : IsSplit G H f) (w₀ w₁ : W) (hne : w₀ ≠ w₁) (heq : f w₁ = f w₀) :
    ∃ (A B : Set V) (g : W → V ⊕ Unit),
      IsSplit G (singleSplit G (f w₀) A B) (splitMap (f w₀)) ∧
      IsSplit (singleSplit G (f w₀) A B) H g ∧
      f = splitMap (f w₀) ∘ g ∧
      (∀ x, g x = Sum.inr () ↔ x = w₀) ∧
      (IsProjExclusive H f → ∀ u ∈ A, u ∉ B) ∧
      (IsProjExclusive H f → IsProjExclusive H g) := by sorry
