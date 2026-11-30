-- Prove2me | solution 1 for octahedron_isMaxClique_024
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T03:50:38.486931+00:00
-- url     : https://prove2.me/submissions/8897dd2d-cc55-4a9f-a3db-8aaf462f96c1

-- Sol generated from MachineLearning/RamseyTheory/OctahedronNotCliqueHelly.lean
import Mathlib
import Definitions.hex_69.hex_b1.Def_MachineLearning_RamseyTheory_OctahedronNotCliqueHelly

/-!
# The octahedron graph `K_{2,2,2}` is not clique-Helly

This file gives a self-contained, minimal formalization of the fact that the
octahedron graph (the complete tripartite graph `K_{2,2,2}`) is **not**
clique-Helly.

The vertex set is `Fin 6`, split into three parts of size two according to
`i / 2`:

* part `0` = `{0, 1}`,
* part `1` = `{2, 3}`,
* part `2` = `{4, 5}`.

Two vertices are adjacent iff they are distinct and lie in different parts.

A graph is *clique-Helly* if every family of maximal cliques that pairwise
intersect has a common vertex.  We exhibit three maximal cliques
`{0,2,4}`, `{0,3,5}`, `{1,2,5}` that pairwise intersect but have empty total
intersection, witnessing the failure of the Helly property.
-/

open SimpleGraph










theorem solution: IsMaxClique octahedron {0, 2, 4} := by
  constructor
  · intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    refine ⟨hxy, ?_⟩
    rcases hx with h|h|h <;> rcases hy with h'|h'|h' <;> subst h <;> subst h' <;> simp_all
  · intro T hT hcl
    obtain ⟨w, hwT, hw⟩ := Set.exists_of_ssubset hT
    have hsub := hT.subset
    have h0 : (0 : Fin 6) ∈ T := hsub (by simp)
    have h2 : (2 : Fin 6) ∈ T := hsub (by simp)
    have h4 : (4 : Fin 6) ∈ T := hsub (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    push_neg at hw
    obtain ⟨hw0, hw2, hw4⟩ := hw
    fin_cases w <;> simp_all
    · exact (hcl h0 hwT (by decide)).2 (by decide)
    · exact (hcl h2 hwT (by decide)).2 (by decide)
    · exact (hcl h4 hwT (by decide)).2 (by decide)
