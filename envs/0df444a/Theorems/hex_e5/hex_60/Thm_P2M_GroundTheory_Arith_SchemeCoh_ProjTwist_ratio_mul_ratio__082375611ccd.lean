-- Prove2me | Theorems.hex_e5.hex_60.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjTwist_ratio_mul_ratio__082375611ccd
-- name    : P2M_GroundTheory_Arith_SchemeCoh_ProjTwist_ratio_mul_ratio__082375611ccd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:39:34.558012+00:00
-- url     : https://prove2.me/theorems/e56058c1-e4d2-54c7-a9b1-ef4b5fd6aaa9
-- title:
--   P2 M Ground Theory Arith Scheme Coh Proj Twist ratio mul ratio  082375611ccd: P2 M Ground Theory Arith Scheme Coh Proj Twist ratio mul ratio  082375611ccd
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Proj Twist ratio mul ratio  082375611ccd construction uses the P2 M Ground Theory Arith Scheme Coh Proj Twist ratio mul ratio  082375611ccd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L99-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean#L99-L114

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {𝒜}

theorem P2M_GroundTheory_Arith_SchemeCoh_ProjTwist_ratio_mul_ratio__082375611ccd {u v w : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) (hw : w ∈ 𝒜 1) :
    resR (inf_le_right : Proj.basicOpen 𝒜 u ⊓ Proj.basicOpen 𝒜 v ≤ Proj.basicOpen 𝒜 v)
        (ratio 𝒜 hv hw) *
      resR (inf_le_left : Proj.basicOpen 𝒜 u ⊓ Proj.basicOpen 𝒜 v ≤ Proj.basicOpen 𝒜 u)
        (ratio 𝒜 hu hv) =
    resR (inf_le_left : Proj.basicOpen 𝒜 u ⊓ Proj.basicOpen 𝒜 v ≤ Proj.basicOpen 𝒜 u)
        (ratio 𝒜 hu hw) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«ProjTwist».«ratio_mul_ratio'» := P2M_GroundTheory_Arith_SchemeCoh_ProjTwist_ratio_mul_ratio__082375611ccd
