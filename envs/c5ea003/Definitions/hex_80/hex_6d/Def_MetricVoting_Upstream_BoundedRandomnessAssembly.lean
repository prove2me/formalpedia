-- Prove2me | Definitions.hex_80.hex_6d.Def_MetricVoting_Upstream_BoundedRandomnessAssembly
-- name    : MetricVoting_Upstream_BoundedRandomnessAssembly
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:03:00.996525+00:00
-- url     : https://prove2.me/theorems/806dd483-6f17-5dd0-b973-73b2691f9b6b
-- title:
--   Assembly of the bounded-randomness mixture
-- statement:
--   This module combines exact rational list mixing with the two metric regimes
--   from Appendix B.  The only inputs are the four component social-cost bounds;
--   the regime split, rational-rounding loss, zero-optimum case, and final supremum
--   over consistent pseudometrics are discharged here.

import Definitions.hex_7f.hex_60.Def_MetricVoting_Upstream_DistortionMixing
import Definitions.hex_42.hex_93.Def_MetricVoting_Upstream_Mixing

/-!
# Assembly of the bounded-randomness mixture

This module combines exact rational list mixing with the two metric regimes
from Appendix B.  The only inputs are the four component social-cost bounds;
the regime split, rational-rounding loss, zero-optimum case, and final supremum
over consistent pseudometrics are discharged here.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped ENNReal

noncomputable section

universe u v

/-- The second rational coefficient is exactly the complement of the first. -/
theorem rational_sub_ratio_eq_one_sub_ratio
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q) :
    ((q - r : Nat) : Real) / q = 1 - (r : Real) / q := by
  have hq0 : (q : Real) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Nat.cast_sub hrq]
  field_simp

/-- Complete final assembly once the Maximal and pruned-list component bounds
have been proved in the two metric regimes. -/
theorem exists_rationalMixList_boundedRandomness
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) {K : Nat}
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q) (hK : 0 < K)
    (maximalList prunedList : KList K C)
    (Strong : ConsistentPseudoMetric sigma → Prop)
    (hstrongMaximal : ∀ d : ConsistentPseudoMetric sigma, Strong d →
      lotterySocialCost d (maximalList.toLottery hK) ≤
        strongMaximalBound * optimalSocialCost d)
    (hstrongPruned : ∀ d : ConsistentPseudoMetric sigma, Strong d →
      lotterySocialCost d (prunedList.toLottery hK) ≤
        strongPrunedBound * optimalSocialCost d)
    (hinconsistentMaximal : ∀ d : ConsistentPseudoMetric sigma, ¬ Strong d →
      lotterySocialCost d (maximalList.toLottery hK) ≤
        inconsistentMaximalBound * optimalSocialCost d)
    (hinconsistentPruned : ∀ d : ConsistentPseudoMetric sigma, ¬ Strong d →
      lotterySocialCost d (prunedList.toLottery hK) ≤
        inconsistentPrunedBound * optimalSocialCost d)
    (hround : |(r : Real) / q -
      boundedRandomnessMu boundedRandomnessL| ≤
        boundedRandomnessFixedGap / 32) :
    ∃ mixedList : KList (q * K) C,
      profileDistortion sigma
          (mixedList.toLottery (Nat.mul_pos hq hK)) ≤
        ENNReal.ofReal (3 - boundedRandomnessFixedGap / 2) := by
  obtain ⟨mixedList, hmix⟩ := expectation_rationalMixList
    r q hrq hq hK maximalList prunedList
  refine ⟨mixedList, profileDistortion_le_of_lotterySocialCost_le sigma
    (mixedList.toLottery (Nat.mul_pos hq hK))
    (3 - boundedRandomnessFixedGap / 2) ?_ ?_⟩
  · have hgapUpper := roundedGap_mem.2
    linarith
  · intro d
    have hcoeff : ((q - r : Nat) : Real) / q =
        1 - (r : Real) / q :=
      rational_sub_ratio_eq_one_sub_ratio r q hrq hq
    have hpnonneg : 0 ≤ (r : Real) / q := by positivity
    have hcompnonneg : 0 ≤ ((q - r : Nat) : Real) / q := by positivity
    have hrounded := fixed_gap_after_rounding ((r : Real) / q) hround
    rw [show lotterySocialCost d
          (mixedList.toLottery (Nat.mul_pos hq hK)) =
        (r : Real) / q *
            lotterySocialCost d (maximalList.toLottery hK) +
          ((q - r : Nat) : Real) / q *
            lotterySocialCost d (prunedList.toLottery hK) by
      simpa only [lotterySocialCost] using hmix (candidateSocialCost d)]
    by_cases hd : Strong d
    · calc
        (r : Real) / q * lotterySocialCost d (maximalList.toLottery hK) +
            ((q - r : Nat) : Real) / q *
              lotterySocialCost d (prunedList.toLottery hK) ≤
          (r : Real) / q *
                (strongMaximalBound * optimalSocialCost d) +
            ((q - r : Nat) : Real) / q *
                (strongPrunedBound * optimalSocialCost d) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hstrongMaximal d hd) hpnonneg)
              (mul_le_mul_of_nonneg_left (hstrongPruned d hd) hcompnonneg)
        _ = mixBound ((r : Real) / q)
              strongMaximalBound strongPrunedBound * optimalSocialCost d := by
            rw [hcoeff]
            unfold mixBound
            ring
        _ ≤ (3 - boundedRandomnessFixedGap / 2) * optimalSocialCost d :=
          mul_le_mul_of_nonneg_right hrounded.1 (optimalSocialCost_nonneg d)
    · calc
        (r : Real) / q * lotterySocialCost d (maximalList.toLottery hK) +
            ((q - r : Nat) : Real) / q *
              lotterySocialCost d (prunedList.toLottery hK) ≤
          (r : Real) / q *
                (inconsistentMaximalBound * optimalSocialCost d) +
            ((q - r : Nat) : Real) / q *
                (inconsistentPrunedBound * optimalSocialCost d) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (hinconsistentMaximal d hd) hpnonneg)
              (mul_le_mul_of_nonneg_left
                (hinconsistentPruned d hd) hcompnonneg)
        _ = mixBound ((r : Real) / q)
              inconsistentMaximalBound inconsistentPrunedBound *
                optimalSocialCost d := by
            rw [hcoeff]
            unfold mixBound
            ring
        _ ≤ (3 - boundedRandomnessFixedGap / 2) * optimalSocialCost d :=
          mul_le_mul_of_nonneg_right hrounded.2 (optimalSocialCost_nonneg d)

/-- Unequal-length form of the final assembly.  It repeats the two components
to length `K₁*K₂`, and hence exposes the absolute output length
`q*(K₁*K₂)` used by the paper. -/
theorem exists_rationalMixLists_boundedRandomness
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) {K₁ K₂ : Nat}
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (maximalList : KList K₁ C) (prunedList : KList K₂ C)
    (Strong : ConsistentPseudoMetric sigma → Prop)
    (hstrongMaximal : ∀ d : ConsistentPseudoMetric sigma, Strong d →
      lotterySocialCost d (maximalList.toLottery hK₁) ≤
        strongMaximalBound * optimalSocialCost d)
    (hstrongPruned : ∀ d : ConsistentPseudoMetric sigma, Strong d →
      lotterySocialCost d (prunedList.toLottery hK₂) ≤
        strongPrunedBound * optimalSocialCost d)
    (hinconsistentMaximal : ∀ d : ConsistentPseudoMetric sigma, ¬ Strong d →
      lotterySocialCost d (maximalList.toLottery hK₁) ≤
        inconsistentMaximalBound * optimalSocialCost d)
    (hinconsistentPruned : ∀ d : ConsistentPseudoMetric sigma, ¬ Strong d →
      lotterySocialCost d (prunedList.toLottery hK₂) ≤
        inconsistentPrunedBound * optimalSocialCost d)
    (hround : |(r : Real) / q -
      boundedRandomnessMu boundedRandomnessL| ≤
        boundedRandomnessFixedGap / 32) :
    ∃ mixedList : KList (q * (K₁ * K₂)) C,
      profileDistortion sigma
          (mixedList.toLottery
            (Nat.mul_pos hq (Nat.mul_pos hK₁ hK₂))) ≤
        ENNReal.ofReal (3 - boundedRandomnessFixedGap / 2) := by
  obtain ⟨mixedList, hmix⟩ := expectation_rationalMixLists
    r q hrq hq hK₁ hK₂ maximalList prunedList
  refine ⟨mixedList, profileDistortion_le_of_lotterySocialCost_le sigma
    (mixedList.toLottery (Nat.mul_pos hq (Nat.mul_pos hK₁ hK₂)))
    (3 - boundedRandomnessFixedGap / 2) ?_ ?_⟩
  · have hgapUpper := roundedGap_mem.2
    linarith
  · intro d
    have hcoeff : ((q - r : Nat) : Real) / q =
        1 - (r : Real) / q :=
      rational_sub_ratio_eq_one_sub_ratio r q hrq hq
    have hpnonneg : 0 ≤ (r : Real) / q := by positivity
    have hcompnonneg : 0 ≤ ((q - r : Nat) : Real) / q := by positivity
    have hrounded := fixed_gap_after_rounding ((r : Real) / q) hround
    rw [show lotterySocialCost d
          (mixedList.toLottery
            (Nat.mul_pos hq (Nat.mul_pos hK₁ hK₂))) =
        (r : Real) / q *
            lotterySocialCost d (maximalList.toLottery hK₁) +
          ((q - r : Nat) : Real) / q *
            lotterySocialCost d (prunedList.toLottery hK₂) by
      simpa only [lotterySocialCost] using hmix (candidateSocialCost d)]
    by_cases hd : Strong d
    · calc
        (r : Real) / q * lotterySocialCost d (maximalList.toLottery hK₁) +
            ((q - r : Nat) : Real) / q *
              lotterySocialCost d (prunedList.toLottery hK₂) ≤
          (r : Real) / q *
                (strongMaximalBound * optimalSocialCost d) +
            ((q - r : Nat) : Real) / q *
                (strongPrunedBound * optimalSocialCost d) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hstrongMaximal d hd) hpnonneg)
              (mul_le_mul_of_nonneg_left (hstrongPruned d hd) hcompnonneg)
        _ = mixBound ((r : Real) / q)
              strongMaximalBound strongPrunedBound * optimalSocialCost d := by
            rw [hcoeff]
            unfold mixBound
            ring
        _ ≤ (3 - boundedRandomnessFixedGap / 2) * optimalSocialCost d :=
          mul_le_mul_of_nonneg_right hrounded.1 (optimalSocialCost_nonneg d)
    · calc
        (r : Real) / q * lotterySocialCost d (maximalList.toLottery hK₁) +
            ((q - r : Nat) : Real) / q *
              lotterySocialCost d (prunedList.toLottery hK₂) ≤
          (r : Real) / q *
                (inconsistentMaximalBound * optimalSocialCost d) +
            ((q - r : Nat) : Real) / q *
                (inconsistentPrunedBound * optimalSocialCost d) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (hinconsistentMaximal d hd) hpnonneg)
              (mul_le_mul_of_nonneg_left
                (hinconsistentPruned d hd) hcompnonneg)
        _ = mixBound ((r : Real) / q)
              inconsistentMaximalBound inconsistentPrunedBound *
                optimalSocialCost d := by
            rw [hcoeff]
            unfold mixBound
            ring
        _ ≤ (3 - boundedRandomnessFixedGap / 2) * optimalSocialCost d :=
          mul_le_mul_of_nonneg_right hrounded.2 (optimalSocialCost_nonneg d)

end

end MetricVoting.Upstream


