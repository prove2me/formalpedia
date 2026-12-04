-- Prove2me | Definitions.hex_06.hex_d7.Def_MetricVoting_Upstream_PrunedStableExistence
-- name    : MetricVoting_Upstream_PrunedStableExistence
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:47:50.928197+00:00
-- url     : https://prove2.me/theorems/06d7ee76-923d-5a4c-8dcb-07e7d21e2b4c
-- title:
--   Absolute-size pruned Stable lists
-- statement:
--   The threshold quasi-kernel is formed inside each election.  The exact Stable
--   existence theorem and the empirical threshold approximation are then applied
--   to its literal candidate subtype.  Forgetting the subtype proof gives one
--   ambient list, of an absolute length, satisfying both component bounds used by
--   the bounded-randomness mixture.

import Definitions.hex_ec.hex_00.Def_MetricVoting_Upstream_PrunedStable
import Definitions.hex_e8.hex_a9.Def_MetricVoting_Upstream_StableRepresentativeApproximation

/-!
# Absolute-size pruned Stable lists

The threshold quasi-kernel is formed inside each election.  The exact Stable
existence theorem and the empirical threshold approximation are then applied
to its literal candidate subtype.  Forgetting the subtype proof gives one
ambient list, of an absolute length, satisfying both component bounds used by
the bounded-randomness mixture.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped ENNReal

noncomputable section

universe u v

/-- Absolute length of the pruned Stable list. -/
def boundedPrunedListLength : Nat := boundedStableSampleN ^ 4

theorem boundedPrunedListLength_pos : 0 < boundedPrunedListLength := by
  exact Nat.pow_pos boundedStableSampleN_pos

/-- Every finite election admits one absolute-size pruned Stable list.  The
same list satisfies the strong-consistency component bound and the universal
component bound. -/
theorem exists_boundedPrunedStableList
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    ∃ L : KList boundedPrunedListLength C,
      (∀ (d : ConsistentPseudoMetric sigma),
        IsStronglyConsistentMetric d boundedStableAlpha
            boundedStableTheta →
          lotterySocialCost d (L.toLottery boundedPrunedListLength_pos) ≤
            strongPrunedBound * optimalSocialCost d) ∧
      (∀ d : ConsistentPseudoMetric sigma,
        lotterySocialCost d (L.toLottery boundedPrunedListLength_pos) ≤
          inconsistentPrunedBound * optimalSocialCost d) := by
  obtain ⟨S, hquasi, hregular, hSnonempty⟩ :=
    exists_thresholdQuasiKernel sigma boundedStableTheta
  letI : Nonempty {c : C // c ∈ S} :=
    ⟨⟨hSnonempty.choose, hSnonempty.choose_spec⟩⟩
  obtain ⟨L, hrepresentative⟩ :=
    exists_boundedRepresentativeApproxStable (restrictProfile sigma S)
  refine ⟨includeList L, ?_, ?_⟩
  · intro d hstrong
    exact prunedStable_strong_cost_le S hSnonempty hquasi hregular
      boundedPrunedListLength_pos L hrepresentative d hstrong
  · intro d
    exact prunedStable_universal_cost_le S hSnonempty hquasi hregular
      boundedPrunedListLength_pos L hrepresentative d

end

end MetricVoting.Upstream


