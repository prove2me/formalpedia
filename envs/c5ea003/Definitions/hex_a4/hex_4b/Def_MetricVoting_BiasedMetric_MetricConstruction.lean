-- Prove2me | Definitions.hex_a4.hex_4b.Def_MetricVoting_BiasedMetric_MetricConstruction
-- name    : MetricVoting_BiasedMetric_MetricConstruction
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:50:53.478504+00:00
-- url     : https://prove2.me/theorems/a44b76eb-cdb7-5d7d-b617-653cc9e582fd
-- title:
--   Construction of the biased metric
-- statement:
--   For a normalized candidate vector `x`, the edge from voter `v` to candidate
--   `j` has length

import Definitions.hex_3a.hex_fc.Def_MetricVoting_BiasedMetric_Definitions
import Definitions.hex_f2.hex_f2.Def_MetricVoting_BiasedMetric_ShortestPath

/-!
# Construction of the biased metric

For a normalized candidate vector `x`, the edge from voter `v` to candidate
`j` has length

`voterGap σ x v / 2 + ellCutoff σ x v j`.

The biased pseudometric is the shortest-path pseudometric of these weights on
the complete voter--candidate bipartite graph.  The main point of the file is
that every direct edge is already a shortest path.  This is the graph argument
from the proof of validity of biased metrics, stated without an injectivity
assumption and hence naturally producing a pseudometric.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric

open scoped ENNReal

noncomputable section

universe u v

variable {V : Type u} {C : Type v}

/-- Half of the largest positive ordinal violation of the candidate vector at
one voter. -/
def voterBase [Fintype C] [Nonempty C] (sigma : Profile V C)
    (x : NormalizedVector C) (voter : V) : ℝ :=
  voterGap sigma x voter / 2

/-- Voter--candidate edge length in the biased metric. -/
def biasedEdgeLength [Fintype C] [Nonempty C] (sigma : Profile V C)
    (x : NormalizedVector C) (voter : V) (candidate : C) : ℝ :=
  voterBase sigma x voter + ellCutoff sigma x voter candidate

theorem voterBase_nonnegative [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) :
    0 ≤ voterBase sigma x voter := by
  exact div_nonneg (voterGap_nonnegative sigma x voter) (by norm_num)

theorem biasedEdgeLength_nonnegative [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (candidate : C) :
    0 ≤ biasedEdgeLength sigma x voter candidate :=
  add_nonneg (voterBase_nonnegative sigma x voter)
    (ellCutoff_nonnegative sigma x voter candidate)

theorem voterBase_le_biasedEdgeLength [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (candidate : C) :
    voterBase sigma x voter ≤ biasedEdgeLength sigma x voter candidate := by
  exact le_add_of_nonneg_right (ellCutoff_nonnegative sigma x voter candidate)

theorem ellCutoff_le_coordinate [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (candidate : C) :
    ellCutoff sigma x voter candidate ≤ x candidate := by
  exact Finset.inf'_le x (self_mem_badCandidates sigma voter candidate)

/-- The definition of `voterBase` is exactly large enough to connect a
candidate coordinate to its cutoff. -/
theorem coordinate_le_two_voterBase_add_ellCutoff [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (candidate : C) :
    x candidate ≤
      2 * voterBase sigma x voter + ellCutoff sigma x voter candidate := by
  classical
  obtain ⟨a, haBad, hcut⟩ :=
    exists_badCandidate_eq_ellCutoff sigma x voter candidate
  by_cases hca : candidate = a
  · subst a
    rw [hcut]
    linarith [voterBase_nonnegative sigma x voter]
  · letI : LinearOrder C := sigma voter
    have hnot : ¬a < candidate := by
      exact (mem_badCandidates_iff sigma voter candidate a).mp haBad
    have hle : candidate ≤ a := le_of_not_gt hnot
    have hlt : candidate < a := lt_of_le_of_ne hle hca
    have hpair :
        pairGap sigma x voter (candidate, a) = max (x candidate - x a) 0 := by
      simp [pairGap, Profile.RanksAbove, Preference.ranksAbove, hlt]
    have hgap := pairGap_le_voterGap sigma x voter candidate a
    rw [hpair] at hgap
    have hdiff : x candidate - x a ≤ voterGap sigma x voter :=
      (le_max_left _ _).trans hgap
    rw [voterBase, hcut]
    linarith

/-- A higher-ranked candidate has no larger cutoff. -/
theorem ellCutoff_mono_of_ranksAbove [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) {a b : C}
    (hab : Profile.RanksAbove sigma voter a b) :
    ellCutoff sigma x voter a ≤ ellCutoff sigma x voter b := by
  classical
  obtain ⟨k, hkBad, hk⟩ := exists_badCandidate_eq_ellCutoff sigma x voter b
  calc
    ellCutoff sigma x voter a ≤ x k := by
      unfold ellCutoff
      apply Finset.inf'_le
      rw [mem_badCandidates_iff]
      intro hka
      exact ((mem_badCandidates_iff sigma voter b k).mp hkBad)
        (Preference.ranksAbove_trans (sigma voter) hka hab)
    _ = ellCutoff sigma x voter b := hk.symm

theorem biasedEdgeLength_mono_of_ranksAbove [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) {a b : C}
    (hab : Profile.RanksAbove sigma voter a b) :
    biasedEdgeLength sigma x voter a ≤ biasedEdgeLength sigma x voter b := by
  unfold biasedEdgeLength
  exact add_le_add le_rfl (ellCutoff_mono_of_ranksAbove sigma x voter hab)

namespace BiasedWalk

open WeightedBipartite

variable [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C)

theorem walkCost_nonnegative {a b : V ⊕ C}
    (p : (graph V C).Walk a b) :
    0 ≤ walkCost (biasedEdgeLength sigma x) p :=
  bot_le

/-- Any walk starting at voter `v` and ending on the candidate side pays at
least the voter base of `v` on its first edge. -/
theorem voterBase_le_walkCost_to_candidate (voter : V) (candidate : C)
    (p : (graph V C).Walk (Sum.inl voter) (Sum.inr candidate)) :
    ENNReal.ofReal (voterBase sigma x voter) ≤
      walkCost (biasedEdgeLength sigma x) p := by
  cases p with
  | @cons _ middle _ h rest =>
      cases middle with
      | inl voter' => simp [graph] at h
      | inr candidate' =>
          simp only [walkCost_cons, edgeWeight_voter_candidate]
          exact (ENNReal.ofReal_le_ofReal
            (voterBase_le_biasedEdgeLength sigma x voter candidate')).trans
              (le_add_of_nonneg_right bot_le)

/-- Candidate-to-voter form of `voterBase_le_walkCost_to_candidate`. -/
theorem voterBase_le_walkCost_from_candidate (candidate : C) (voter : V)
    (p : (graph V C).Walk (Sum.inr candidate) (Sum.inl voter)) :
    ENNReal.ofReal (voterBase sigma x voter) ≤
      walkCost (biasedEdgeLength sigma x) p := by
  rw [← walkCost_reverse (biasedEdgeLength sigma x) p]
  exact voterBase_le_walkCost_to_candidate sigma x voter candidate p.reverse

/-- The direct voter--candidate edge is no longer than any alternating walk
with the same endpoints. -/
theorem directEdge_le_walkCost (candidate : C) (voter : V)
    (p : (graph V C).Walk (Sum.inr candidate) (Sum.inl voter)) :
    ENNReal.ofReal (biasedEdgeLength sigma x voter candidate) ≤
      walkCost (biasedEdgeLength sigma x) p := by
  cases p with
  | @cons _ middle _ h₁ rest =>
      cases middle with
      | inr candidate' => simp [graph] at h₁
      | inl firstVoter =>
          cases rest with
          | nil => simp
          | @cons _ next _ h₂ tail =>
              cases next with
              | inl voter' => simp [graph] at h₂
              | inr nextCandidate =>
                  have htail := voterBase_le_walkCost_from_candidate
                    sigma x nextCandidate voter tail
                  have hreal :
                      biasedEdgeLength sigma x voter candidate ≤
                        biasedEdgeLength sigma x firstVoter candidate +
                          biasedEdgeLength sigma x firstVoter nextCandidate +
                            voterBase sigma x voter := by
                    have hcoord := coordinate_le_two_voterBase_add_ellCutoff
                      sigma x firstVoter candidate
                    have hcut := ellCutoff_le_coordinate sigma x voter candidate
                    have hb₁ := voterBase_nonnegative sigma x firstVoter
                    have hb₂ := voterBase_nonnegative sigma x voter
                    have hc₂ := ellCutoff_nonnegative sigma x firstVoter nextCandidate
                    unfold biasedEdgeLength at ⊢
                    linarith
                  calc
                    ENNReal.ofReal (biasedEdgeLength sigma x voter candidate) ≤
                        ENNReal.ofReal
                          (biasedEdgeLength sigma x firstVoter candidate +
                            biasedEdgeLength sigma x firstVoter nextCandidate +
                              voterBase sigma x voter) :=
                      ENNReal.ofReal_le_ofReal hreal
                    _ = ENNReal.ofReal (biasedEdgeLength sigma x firstVoter candidate) +
                          ENNReal.ofReal (biasedEdgeLength sigma x firstVoter nextCandidate) +
                            ENNReal.ofReal (voterBase sigma x voter) := by
                      rw [ENNReal.ofReal_add
                        (add_nonneg
                          (biasedEdgeLength_nonnegative sigma x firstVoter candidate)
                          (biasedEdgeLength_nonnegative sigma x firstVoter nextCandidate))
                        (voterBase_nonnegative sigma x voter),
                        ENNReal.ofReal_add
                          (biasedEdgeLength_nonnegative sigma x firstVoter candidate)
                          (biasedEdgeLength_nonnegative sigma x firstVoter nextCandidate)]
                    _ ≤ ENNReal.ofReal (biasedEdgeLength sigma x firstVoter candidate) +
                          ENNReal.ofReal (biasedEdgeLength sigma x firstVoter nextCandidate) +
                            walkCost (biasedEdgeLength sigma x) tail :=
                      add_le_add_right htail _
                    _ = walkCost (biasedEdgeLength sigma x)
                          (.cons h₁ (.cons h₂ tail)) := by
                      simp [walkCost_cons, add_assoc]

end BiasedWalk

/-- In the biased shortest-path pseudometric, every voter--candidate edge is
already a shortest path. -/
theorem pathEDist_biasedEdgeLength [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (candidate : C) :
    WeightedBipartite.pathEDist (biasedEdgeLength sigma x)
        (Sum.inl voter) (Sum.inr candidate) =
      ENNReal.ofReal (biasedEdgeLength sigma x voter candidate) := by
  apply le_antisymm
  · exact WeightedBipartite.pathEDist_voter_candidate_le _ _ _
  · unfold WeightedBipartite.pathEDist
    apply le_iInf
    intro p
    rw [← WeightedBipartite.walkCost_reverse (biasedEdgeLength sigma x) p]
    exact BiasedWalk.directEdge_le_walkCost sigma x candidate voter p.reverse

/-- The real shortest-path distance from a voter to a candidate is the biased
edge formula. -/
theorem pseudoDistance_biased_voter_candidate [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (candidate : C) :
    pseudoDistance
        (WeightedBipartite.toPseudoMetricSpace (biasedEdgeLength sigma x))
        (Sum.inl voter) (Sum.inr candidate) =
      biasedEdgeLength sigma x voter candidate := by
  rw [WeightedBipartite.pseudoDistance_eq_toReal_pathEDist,
    pathEDist_biasedEdgeLength]
  exact ENNReal.toReal_ofReal (biasedEdgeLength_nonnegative sigma x voter candidate)

/-- The bundled consistent biased pseudometric induced by a normalized vector. -/
def biasedConsistentPseudoMetric [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) : ConsistentPseudoMetric sigma where
  space := WeightedBipartite.toPseudoMetricSpace (biasedEdgeLength sigma x)
  consistent := by
    intro voter a b hab
    rw [pseudoDistance_biased_voter_candidate,
      pseudoDistance_biased_voter_candidate]
    exact biasedEdgeLength_mono_of_ranksAbove sigma x voter hab

@[simp]
theorem biasedConsistentPseudoMetric_voterCandidateDistance
    [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (candidate : C) :
    (biasedConsistentPseudoMetric sigma x).voterCandidateDistance voter candidate =
      biasedEdgeLength sigma x voter candidate :=
  pseudoDistance_biased_voter_candidate sigma x voter candidate

end

end MetricVoting.BiasedMetric


