-- Prove2me | Definitions.hex_f2.hex_f2.Def_MetricVoting_BiasedMetric_ShortestPath
-- name    : MetricVoting_BiasedMetric_ShortestPath
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:33:28.503745+00:00
-- url     : https://prove2.me/theorems/f2f2107f-14df-5315-bcb5-068397bc7fd2
-- title:
--   Shortest-path pseudometrics on complete bipartite graphs
-- statement:
--   The biased metric is most naturally defined by putting a nonnegative weight on
--   every voter--candidate edge and taking shortest-path distance.  This file
--   contains the small generic construction needed for that definition.  Path
--   lengths first take values in `ENNReal`; the direct one- or two-edge walks show
--   that every distance is finite, so the resulting pseudoemetric is converted to
--   a real-valued pseudometric without any compactness or choice of a shortest
--   walk.

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.ENNReal.Operations
import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Shortest-path pseudometrics on complete bipartite graphs

The biased metric is most naturally defined by putting a nonnegative weight on
every voter--candidate edge and taking shortest-path distance.  This file
contains the small generic construction needed for that definition.  Path
lengths first take values in `ENNReal`; the direct one- or two-edge walks show
that every distance is finite, so the resulting pseudoemetric is converted to
a real-valued pseudometric without any compactness or choice of a shortest
walk.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric.WeightedBipartite

open scoped ENNReal

noncomputable section

universe u v

/-- The complete bipartite graph whose two vertex classes are `V` and `C`. -/
abbrev graph (V : Type u) (C : Type v) : SimpleGraph (V ⊕ C) :=
  completeBipartiteGraph V C

/-- Symmetric extended edge weight associated with a voter--candidate weight.
The same-side cases are irrelevant because they are not graph edges. -/
def edgeWeight {V : Type u} {C : Type v} (weight : V → C → ℝ) :
    (V ⊕ C) → (V ⊕ C) → ENNReal
  | Sum.inl voter, Sum.inr candidate
  | Sum.inr candidate, Sum.inl voter => ENNReal.ofReal (weight voter candidate)
  | _, _ => 0

@[simp]
theorem edgeWeight_voter_candidate {V : Type u} {C : Type v}
    (weight : V → C → ℝ) (voter : V) (candidate : C) :
    edgeWeight weight (Sum.inl voter) (Sum.inr candidate) =
      ENNReal.ofReal (weight voter candidate) :=
  rfl

@[simp]
theorem edgeWeight_candidate_voter {V : Type u} {C : Type v}
    (weight : V → C → ℝ) (candidate : C) (voter : V) :
    edgeWeight weight (Sum.inr candidate) (Sum.inl voter) =
      ENNReal.ofReal (weight voter candidate) :=
  rfl

theorem edgeWeight_comm {V : Type u} {C : Type v}
    (weight : V → C → ℝ) (a b : V ⊕ C) :
    edgeWeight weight a b = edgeWeight weight b a := by
  cases a <;> cases b <;> rfl

/-- Sum of the edge weights along a graph walk. -/
def walkCost {V : Type u} {C : Type v} (weight : V → C → ℝ) :
    {a b : V ⊕ C} → (graph V C).Walk a b → ENNReal
  | _, _, .nil => 0
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ _h p =>
      edgeWeight weight a b + walkCost weight p

@[simp]
theorem walkCost_nil {V : Type u} {C : Type v} (weight : V → C → ℝ)
    (a : V ⊕ C) :
    walkCost weight (.nil : (graph V C).Walk a a) = 0 :=
  rfl

@[simp]
theorem walkCost_cons {V : Type u} {C : Type v} (weight : V → C → ℝ)
    {a b c : V ⊕ C} (h : (graph V C).Adj a b)
    (p : (graph V C).Walk b c) :
    walkCost weight (.cons h p) =
      edgeWeight weight a b + walkCost weight p :=
  rfl

@[simp]
theorem walkCost_append {V : Type u} {C : Type v} (weight : V → C → ℝ)
    {a b c : V ⊕ C} (p : (graph V C).Walk a b)
    (q : (graph V C).Walk b c) :
    walkCost weight (p.append q) = walkCost weight p + walkCost weight q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

@[simp]
theorem walkCost_reverse {V : Type u} {C : Type v} (weight : V → C → ℝ)
    {a b : V ⊕ C} (p : (graph V C).Walk a b) :
    walkCost weight p.reverse = walkCost weight p := by
  induction p with
  | nil => simp
  | cons h p ih =>
      simp [SimpleGraph.Walk.reverse_cons, walkCost_append, ih,
        edgeWeight_comm, add_comm]

/-- Extended shortest-path distance, defined as the infimum of all walk
costs. -/
def pathEDist {V : Type u} {C : Type v} (weight : V → C → ℝ)
    (a b : V ⊕ C) : ENNReal :=
  ⨅ p : (graph V C).Walk a b, walkCost weight p

theorem pathEDist_self {V : Type u} {C : Type v} (weight : V → C → ℝ)
    (a : V ⊕ C) : pathEDist weight a a = 0 := by
  apply le_antisymm
  · exact (iInf_le (fun p : (graph V C).Walk a a ↦ walkCost weight p) .nil).trans_eq rfl
  · exact bot_le

theorem pathEDist_comm {V : Type u} {C : Type v} (weight : V → C → ℝ)
    (a b : V ⊕ C) : pathEDist weight a b = pathEDist weight b a := by
  apply le_antisymm
  · unfold pathEDist
    apply le_iInf
    intro p
    exact (iInf_le (fun q : (graph V C).Walk a b ↦ walkCost weight q) p.reverse).trans_eq
      (walkCost_reverse weight p)
  · unfold pathEDist
    apply le_iInf
    intro p
    exact (iInf_le (fun q : (graph V C).Walk b a ↦ walkCost weight q) p.reverse).trans_eq
      (walkCost_reverse weight p)

theorem pathEDist_triangle {V : Type u} {C : Type v} (weight : V → C → ℝ)
    (a b c : V ⊕ C) :
    pathEDist weight a c ≤ pathEDist weight a b + pathEDist weight b c := by
  unfold pathEDist
  rw [ENNReal.iInf_add]
  simp_rw [ENNReal.add_iInf]
  apply le_iInf
  intro p
  apply le_iInf
  intro q
  exact (iInf_le
    (fun r : (graph V C).Walk a c ↦ walkCost weight r) (p.append q)).trans_eq
      (walkCost_append weight p q)

/-- A one-edge path bounds voter--candidate shortest-path distance. -/
theorem pathEDist_voter_candidate_le {V : Type u} {C : Type v}
    (weight : V → C → ℝ) (voter : V) (candidate : C) :
    pathEDist weight (Sum.inl voter) (Sum.inr candidate) ≤
      ENNReal.ofReal (weight voter candidate) := by
  let h : (graph V C).Adj (Sum.inl voter) (Sum.inr candidate) := by simp [graph]
  exact (iInf_le
    (fun p : (graph V C).Walk (Sum.inl voter) (Sum.inr candidate) ↦
      walkCost weight p) h.toWalk).trans_eq (by simp)

/-- The shortest-path extended distance is finite when both vertex classes are
nonempty. -/
theorem pathEDist_ne_top {V : Type u} {C : Type v} [Nonempty V] [Nonempty C]
    (weight : V → C → ℝ) (a b : V ⊕ C) :
    pathEDist weight a b ≠ ⊤ := by
  classical
  cases a with
  | inl voter =>
      cases b with
      | inl voter' =>
          let candidate : C := Classical.choice inferInstance
          let h₁ : (graph V C).Adj (Sum.inl voter) (Sum.inr candidate) := by simp [graph]
          let h₂ : (graph V C).Adj (Sum.inr candidate) (Sum.inl voter') := by simp [graph]
          have hle := iInf_le
            (fun p : (graph V C).Walk (Sum.inl voter) (Sum.inl voter') ↦ walkCost weight p)
            (.cons h₁ h₂.toWalk)
          exact ne_top_of_le_ne_top (by simp) hle
      | inr candidate =>
          exact ne_top_of_le_ne_top (by simp)
            (pathEDist_voter_candidate_le weight voter candidate)
  | inr candidate =>
      cases b with
      | inl voter =>
          rw [pathEDist_comm]
          exact ne_top_of_le_ne_top (by simp)
            (pathEDist_voter_candidate_le weight voter candidate)
      | inr candidate' =>
          let voter : V := Classical.choice inferInstance
          let h₁ : (graph V C).Adj (Sum.inr candidate) (Sum.inl voter) := by simp [graph]
          let h₂ : (graph V C).Adj (Sum.inl voter) (Sum.inr candidate') := by simp [graph]
          have hle := iInf_le
            (fun p : (graph V C).Walk (Sum.inr candidate) (Sum.inr candidate') ↦ walkCost weight p)
            (.cons h₁ h₂.toWalk)
          exact ne_top_of_le_ne_top (by simp) hle

/-- The pseudoemetric generated by the weighted complete bipartite graph. -/
@[reducible]
def toPseudoEMetricSpace {V : Type u} {C : Type v} (weight : V → C → ℝ) :
    PseudoEMetricSpace (V ⊕ C) :=
  PseudoEMetricSpace.ofEDist (pathEDist weight)
    (pathEDist_self weight) (pathEDist_comm weight) (pathEDist_triangle weight)

/-- The real-valued shortest-path pseudometric. -/
@[reducible]
def toPseudoMetricSpace {V : Type u} {C : Type v} [Nonempty V] [Nonempty C]
    (weight : V → C → ℝ) : PseudoMetricSpace (V ⊕ C) := by
  letI : PseudoEMetricSpace (V ⊕ C) := toPseudoEMetricSpace weight
  exact PseudoEMetricSpace.toPseudoMetricSpace (pathEDist_ne_top weight)

theorem pseudoDistance_eq_toReal_pathEDist {V : Type u} {C : Type v}
    [Nonempty V] [Nonempty C] (weight : V → C → ℝ) (a b : V ⊕ C) :
    MetricVoting.pseudoDistance (toPseudoMetricSpace weight) a b =
      (pathEDist weight a b).toReal :=
  rfl

end

end MetricVoting.BiasedMetric.WeightedBipartite


