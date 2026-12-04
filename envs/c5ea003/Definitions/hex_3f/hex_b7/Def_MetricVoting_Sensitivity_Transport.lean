-- Prove2me | Definitions.hex_3f.hex_b7.Def_MetricVoting_Sensitivity_Transport
-- name    : MetricVoting_Sensitivity_Transport
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:10:46.295481+00:00
-- url     : https://prove2.me/theorems/3fb7f574-0f7b-5715-844c-1ee9ee362dac
-- title:
--   From weighted Gibbs discrepancy to candidate transport
-- statement:
--   The generic theorem in this file is the formal version of the unmatched-list
--   transport step in the proof of `thm:gibbs-over-lists`.

import Definitions.hex_47.hex_33.Def_MetricVoting_Gibbs_WeightedStability
import Definitions.hex_f5.hex_5a.Def_MetricVoting_Transport_KernelDiscrepancy
import Definitions.hex_2f.hex_ac.Def_MetricVoting_Transport_MetricBound

/-!
# From weighted Gibbs discrepancy to candidate transport

The generic theorem in this file is the formal version of the unmatched-list
transport step in the proof of `thm:gibbs-over-lists`.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal Classical

noncomputable section

universe u v w

namespace Gibbs

variable {Ω : Type u} {V : Type v} {C : Type w} {σ : Profile V C}

/-- One side of the kernel-mixture transport cost is controlled by the
energy-weighted positive discrepancy.  Infinite-energy states contribute no
positive mass under their own Gibbs law. -/
theorem weightedKernelTransportSide_le
    [Fintype Ω] [Fintype C]
    (d : ConsistentPseudoMetric σ)
    (η A : ℝ) (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (p : Ω → Lottery C) (o : C)
    (hA : 0 ≤ A)
    (hcost : ∀ ω, E ω ≠ ⊤ →
      Transport.candidateExpectedDistance d (p ω) o ≤
        A * (1 + finiteEnergy E ω)) :
    (∑ ω : Ω,
      max (Lottery.realMass (distribution η E hfinite) ω -
          Lottery.realMass (distribution η E' hfinite') ω) 0 *
        Transport.candidateExpectedDistance d (p ω) o) ≤
      A * weightedPositiveDiscrepancy η E E' hfinite hfinite' := by
  calc
    (∑ ω : Ω,
      max (Lottery.realMass (distribution η E hfinite) ω -
          Lottery.realMass (distribution η E' hfinite') ω) 0 *
        Transport.candidateExpectedDistance d (p ω) o) ≤
        ∑ ω : Ω,
          positivePart (probability η E hfinite ω -
              probability η E' hfinite' ω) *
            (A * (1 + finiteEnergy E ω)) := by
      apply Finset.sum_le_sum
      intro ω _
      change positivePart (probability η E hfinite ω -
          probability η E' hfinite' ω) *
            Transport.candidateExpectedDistance d (p ω) o ≤ _
      by_cases hω : E ω = ⊤
      · rw [probability_apply_of_infinite η E hfinite ω hω]
        rw [positivePart_sub_eq_zero
          (probability_nonneg η E' hfinite' ω)]
        simp
      · exact mul_le_mul_of_nonneg_left (hcost ω hω) (by
          exact le_max_right _ _)
    _ = A * weightedPositiveDiscrepancy η E E' hfinite hfinite' := by
      rw [weightedPositiveDiscrepancy, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring

/-- The common-mass coupling together with two one-sided cost bounds yields
the exact energy-weighted transport estimate used in the manuscript. -/
theorem candidateEMD_inducedLottery_le_weightedDiscrepancy
    [Fintype Ω] [Fintype C]
    (d : ConsistentPseudoMetric σ)
    (η A A' : ℝ) (E E' : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (p : Ω → Lottery C) (o : C)
    (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hcost : ∀ ω, E ω ≠ ⊤ →
      Transport.candidateExpectedDistance d (p ω) o ≤
        A * (1 + finiteEnergy E ω))
    (hcost' : ∀ ω, E' ω ≠ ⊤ →
      Transport.candidateExpectedDistance d (p ω) o ≤
        A' * (1 + finiteEnergy E' ω)) :
    Transport.candidateEMD d
        (inducedLottery η E hfinite p) (inducedLottery η E' hfinite' p) ≤
      A * weightedPositiveDiscrepancy η E E' hfinite hfinite' +
        A' * weightedPositiveDiscrepancy η E' E hfinite' hfinite := by
  letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
  calc
    Transport.candidateEMD d
        (inducedLottery η E hfinite p) (inducedLottery η E' hfinite' p) ≤
      (∑ ω : Ω,
        max (Lottery.realMass (distribution η E hfinite) ω -
            Lottery.realMass (distribution η E' hfinite') ω) 0 *
          Transport.candidateExpectedDistance d (p ω) o) +
      ∑ ω : Ω,
        max (Lottery.realMass (distribution η E' hfinite') ω -
            Lottery.realMass (distribution η E hfinite) ω) 0 *
          Transport.candidateExpectedDistance d (p ω) o := by
        exact Transport.emd_kernelMixture_le_weighted_excess
          (distribution η E hfinite) (distribution η E' hfinite') p o
    _ ≤ A * weightedPositiveDiscrepancy η E E' hfinite hfinite' +
        A' * weightedPositiveDiscrepancy η E' E hfinite' hfinite :=
      add_le_add
        (weightedKernelTransportSide_le d η A E E' hfinite hfinite'
          p o hA hcost)
        (weightedKernelTransportSide_le d η A' E' E hfinite' hfinite
          p o hA' hcost')

end Gibbs

end

end MetricVoting


