-- Prove2me | Definitions.hex_e0.hex_22.Def_MetricVoting_SocialChoice
-- name    : MetricVoting_SocialChoice
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:55:22.699498+00:00
-- url     : https://prove2.me/theorems/e0225274-195c-58c5-b55d-05ddf683f7fd
-- title:
--   Paper-level consequences of the social-choice definitions

import Definitions.hex_a6.hex_bf.Def_MetricVoting_SocialChoice_Privacy
import Definitions.hex_7c.hex_e0.Def_MetricVoting_SocialChoice_Equivariance

/-!
# Paper-level consequences of the social-choice definitions
-/

set_option autoImplicit false

namespace MetricVoting

open scoped ENNReal

noncomputable section

universe u v

/-- Source line 219: finite distortion forces zero rule cost on every
zero-optimum consistent pseudometric instance. -/
theorem finiteDistortion_zero_cost_of_zero_optimum
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : VotingRule V C) (hfinite : ruleDistortion F ≠ ⊤)
    (σ : Profile V C) (d : ConsistentPseudoMetric σ)
    (hopt : optimalSocialCost d = 0) :
    lotterySocialCost d (F σ) = 0 := by
  by_contra hcost
  have hcostpos : 0 < lotterySocialCost d (F σ) :=
    lt_of_le_of_ne (lotterySocialCost_nonneg d (F σ)) (Ne.symm hcost)
  have hratio_top : distortionRatio d (F σ) = ⊤ := by
    rw [distortionRatio, hopt]
    exact extendedRatio_pos_zero hcostpos
  have hratio_le : distortionRatio d (F σ) ≤ ruleDistortion F :=
    (le_iSup (fun d' : ConsistentPseudoMetric σ ↦ distortionRatio d' (F σ)) d).trans
      (le_iSup (fun τ : Profile V C ↦ profileDistortion τ (F τ)) σ)
  rw [hratio_top] at hratio_le
  exact hfinite (top_unique hratio_le)

end

end MetricVoting


