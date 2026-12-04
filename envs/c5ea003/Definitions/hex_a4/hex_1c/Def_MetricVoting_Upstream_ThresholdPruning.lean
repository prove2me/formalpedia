-- Prove2me | Definitions.hex_a4.hex_1c.Def_MetricVoting_Upstream_ThresholdPruning
-- name    : MetricVoting_Upstream_ThresholdPruning
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:43:37.260417+00:00
-- url     : https://prove2.me/theorems/a41c5541-f26b-5919-98bc-47be607a619a
-- title:
--   Threshold quasi-kernel pruning
-- statement:
--   The weighted majority tournament is thresholded and pruned to a quasi-kernel.
--   Independence of the quasi-kernel is exactly regularity of the remaining
--   profile, while its radius-two property gives the one-hop/two-hop case split.

import Definitions.hex_52.hex_cd.Def_MetricVoting_Upstream_FiniteGame
import Definitions.hex_e0.hex_86.Def_MetricVoting_Upstream_QuasiKernel

/-!
# Threshold quasi-kernel pruning

The weighted majority tournament is thresholded and pruned to a quasi-kernel.
Independence of the quasi-kernel is exactly regularity of the remaining
profile, while its radius-two property gives the one-hop/two-hop case split.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

noncomputable section

universe u v

/-- Directed threshold edge in the weighted pairwise tournament. -/
def thresholdEdge {V : Type u} {C : Type v} [Fintype V]
    (sigma : Profile V C) (theta : Real) (a b : C) : Prop :=
  a ≠ b ∧ theta ≤ pairwiseFraction sigma a b

/-- No pair of distinct retained candidates has pairwise support reaching the
threshold. -/
def IsThetaRegularOn {V : Type u} {C : Type v} [Fintype V]
    (sigma : Profile V C) (theta : Real) (S : Finset C) : Prop :=
  ∀ {a}, a ∈ S → ∀ {b}, b ∈ S → a ≠ b →
    pairwiseFraction sigma a b < theta

theorem thetaRegularOn_of_thresholdIndependent
    {V : Type u} {C : Type v} [Fintype V]
    (sigma : Profile V C) (theta : Real) (S : Finset C)
    (hS : IsDirectedIndependent (thresholdEdge sigma theta) S) :
    IsThetaRegularOn sigma theta S := by
  intro a ha b hb hab
  exact lt_of_not_ge fun htheta ↦ hS ha hb hab ⟨hab, htheta⟩

theorem quasiKernel_nonempty
    {C : Type v} [Fintype C] [Nonempty C]
    {edge : C → C → Prop} {S : Finset C}
    (hS : IsQuasiKernel edge S) : S.Nonempty := by
  let x : C := Classical.choice inferInstance
  rcases hS.2 x with hx | ⟨u, hu, _hedge⟩
  · exact ⟨x, hx⟩
  · exact ⟨u, hu⟩

/-- Threshold pruning always returns a nonempty regular quasi-kernel. -/
theorem exists_thresholdQuasiKernel
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (theta : Real) :
    ∃ S : Finset C,
      IsQuasiKernel (thresholdEdge sigma theta) S ∧
        IsThetaRegularOn sigma theta S ∧ S.Nonempty := by
  obtain ⟨S, hS⟩ := exists_quasiKernel (thresholdEdge sigma theta)
  exact ⟨S, hS,
    thetaRegularOn_of_thresholdIndependent sigma theta S hS.1,
    quasiKernel_nonempty hS⟩

/-- A candidate outside a threshold quasi-kernel is reached either by one
threshold edge or by two threshold edges, with the intermediate candidate
also outside the quasi-kernel. -/
theorem thresholdQuasiKernel_hop_cases
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (theta : Real) (S : Finset C)
    (hS : IsQuasiKernel (thresholdEdge sigma theta) S)
    (o : C) (ho : o ∉ S) :
    (∃ j ∈ S, j ≠ o ∧ theta ≤ pairwiseFraction sigma j o) ∨
      ∃ j ∈ S, ∃ k : C,
        k ∉ S ∧ j ≠ k ∧ k ≠ o ∧
          theta ≤ pairwiseFraction sigma j k ∧
          theta ≤ pairwiseFraction sigma k o := by
  rcases hS.2 o with hoS | ⟨j, hjS, hjo | ⟨k, hjk, hko⟩⟩
  · exact (ho hoS).elim
  · exact Or.inl ⟨j, hjS, hjo.1, hjo.2⟩
  · have hkS : k ∉ S := by
      intro hkS
      exact hS.1 hjS hkS hjk.1 hjk
    exact Or.inr ⟨j, hjS, k, hkS, hjk.1, hko.1, hjk.2, hko.2⟩

/-- The complete membership/one-hop/two-hop decomposition. -/
theorem thresholdQuasiKernel_cases
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (theta : Real) (S : Finset C)
    (hS : IsQuasiKernel (thresholdEdge sigma theta) S)
    (o : C) :
    o ∈ S ∨
      (∃ j ∈ S, j ≠ o ∧ theta ≤ pairwiseFraction sigma j o) ∨
      ∃ j ∈ S, ∃ k : C,
        k ∉ S ∧ j ≠ k ∧ k ≠ o ∧
          theta ≤ pairwiseFraction sigma j k ∧
          theta ≤ pairwiseFraction sigma k o := by
  by_cases ho : o ∈ S
  · exact Or.inl ho
  · exact Or.inr (thresholdQuasiKernel_hop_cases sigma theta S hS o ho)

end

end MetricVoting.Upstream


