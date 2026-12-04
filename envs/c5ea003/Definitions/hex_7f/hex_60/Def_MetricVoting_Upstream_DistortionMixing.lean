-- Prove2me | Definitions.hex_7f.hex_60.Def_MetricVoting_Upstream_DistortionMixing
-- name    : MetricVoting_Upstream_DistortionMixing
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:55:26.297496+00:00
-- url     : https://prove2.me/theorems/7f6054b9-165c-50aa-bcf4-034bf967ae9f
-- title:
--   Convexity of profile distortion for exact rational list mixtures
-- statement:
--   The bounded-randomness construction mixes two uniform lists.  This file
--   bridges the point-mass calculation to the manuscript's `ENNReal` distortion,
--   including the zero-optimum case.  In particular, finite component bounds force
--   zero social cost whenever the optimum is zero, so no extra nondegeneracy
--   assumption is needed.

import Definitions.hex_4d.hex_39.Def_MetricVoting_Upstream_ListMixing

/-!
# Convexity of profile distortion for exact rational list mixtures

The bounded-randomness construction mixes two uniform lists.  This file
bridges the point-mass calculation to the manuscript's `ENNReal` distortion,
including the zero-optimum case.  In particular, finite component bounds force
zero social cost whenever the optimum is zero, so no extra nondegeneracy
assumption is needed.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped ENNReal

noncomputable section

universe u v

/-- A finite profile-distortion bound gives the corresponding real social-cost
inequality for every consistent pseudometric, including zero-optimum metrics. -/
theorem lotterySocialCost_le_of_profileDistortion_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (B : Real) (hB : 0 ≤ B)
    (hprofile : profileDistortion sigma p ≤ ENNReal.ofReal B)
    (d : ConsistentPseudoMetric sigma) :
    lotterySocialCost d p ≤ B * optimalSocialCost d := by
  have hratio : distortionRatio d p ≤ ENNReal.ofReal B :=
    (le_iSup (fun d' : ConsistentPseudoMetric sigma ↦ distortionRatio d' p) d).trans
      hprofile
  by_cases hoptZero : optimalSocialCost d = 0
  · have hcostZero : lotterySocialCost d p = 0 := by
      by_contra hcost
      have hcostPos : 0 < lotterySocialCost d p :=
        lt_of_le_of_ne (lotterySocialCost_nonneg d p) (Ne.symm hcost)
      have hratioTop : distortionRatio d p = ⊤ := by
        rw [distortionRatio, hoptZero]
        exact extendedRatio_pos_zero hcostPos
      rw [hratioTop] at hratio
      exact ENNReal.ofReal_ne_top (top_unique hratio)
    simp [hcostZero, hoptZero]
  · have hoptPos : 0 < optimalSocialCost d :=
      lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hoptZero)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hratio
    rw [distortionRatio, extendedRatio_of_pos_denominator hoptPos,
      ENNReal.toReal_ofReal
        (div_nonneg (lotterySocialCost_nonneg d p) hoptPos.le),
      ENNReal.toReal_ofReal hB] at hreal
    exact (div_le_iff₀ hoptPos).mp hreal

/-- A real social-cost inequality implies the corresponding extended
distortion-ratio inequality, without assuming that the optimum is positive. -/
theorem distortionRatio_le_of_lotterySocialCost_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    {sigma : Profile V C} (p : Lottery C) (d : ConsistentPseudoMetric sigma)
    (B : Real) (hB : 0 ≤ B)
    (hcost : lotterySocialCost d p ≤ B * optimalSocialCost d) :
    distortionRatio d p ≤ ENNReal.ofReal B := by
  by_cases hoptZero : optimalSocialCost d = 0
  · have hcostZero : lotterySocialCost d p = 0 := by
      apply le_antisymm
      · simpa [hoptZero] using hcost
      · exact lotterySocialCost_nonneg d p
    simp [distortionRatio, extendedRatio, hcostZero, hoptZero]
  · have hoptPos : 0 < optimalSocialCost d :=
      lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hoptZero)
    rw [distortionRatio, extendedRatio_of_pos_denominator hoptPos]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hoptPos).2 hcost)

/-- Uniform real social-cost control over all consistent pseudometrics gives a
profile-distortion bound. -/
theorem profileDistortion_le_of_lotterySocialCost_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (B : Real) (hB : 0 ≤ B)
    (hcost : ∀ d : ConsistentPseudoMetric sigma,
      lotterySocialCost d p ≤ B * optimalSocialCost d) :
    profileDistortion sigma p ≤ ENNReal.ofReal B := by
  exact iSup_le fun d ↦
    distortionRatio_le_of_lotterySocialCost_le p d B hB (hcost d)

/-- Profile distortion is convex under the exact rational mixture of two
equal-length uniform lists.  The witness list has the explicit length `q*K`. -/
theorem exists_rationalMixList_profileDistortion_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) {K : Nat}
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q) (hK : 0 < K)
    (L M : KList K C) (x y : Real) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hL : profileDistortion sigma (L.toLottery hK) ≤ ENNReal.ofReal x)
    (hM : profileDistortion sigma (M.toLottery hK) ≤ ENNReal.ofReal y) :
    ∃ U : KList (q * K) C,
      profileDistortion sigma (U.toLottery (Nat.mul_pos hq hK)) ≤
        ENNReal.ofReal
          ((r : Real) / q * x + ((q - r : Nat) : Real) / q * y) := by
  obtain ⟨U, hU⟩ := expectation_rationalMixList r q hrq hq hK L M
  refine ⟨U, profileDistortion_le_of_lotterySocialCost_le sigma
    (U.toLottery (Nat.mul_pos hq hK)) _ ?_ ?_⟩
  · have ha : 0 ≤ (r : Real) / q := by positivity
    have hb : 0 ≤ ((q - r : Nat) : Real) / q := by positivity
    positivity
  · intro d
    have hLcost := lotterySocialCost_le_of_profileDistortion_le
      sigma (L.toLottery hK) x hx hL d
    have hMcost := lotterySocialCost_le_of_profileDistortion_le
      sigma (M.toLottery hK) y hy hM d
    rw [show lotterySocialCost d (U.toLottery (Nat.mul_pos hq hK)) =
        (r : Real) / q * lotterySocialCost d (L.toLottery hK) +
          ((q - r : Nat) : Real) / q *
            lotterySocialCost d (M.toLottery hK) by
      simpa only [lotterySocialCost] using hU (candidateSocialCost d)]
    calc
      (r : Real) / q * lotterySocialCost d (L.toLottery hK) +
          ((q - r : Nat) : Real) / q *
            lotterySocialCost d (M.toLottery hK) ≤
        (r : Real) / q * (x * optimalSocialCost d) +
          ((q - r : Nat) : Real) / q *
            (y * optimalSocialCost d) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hLcost (by positivity))
            (mul_le_mul_of_nonneg_left hMcost (by positivity))
      _ = ((r : Real) / q * x + ((q - r : Nat) : Real) / q * y) *
          optimalSocialCost d := by ring

end

end MetricVoting.Upstream


