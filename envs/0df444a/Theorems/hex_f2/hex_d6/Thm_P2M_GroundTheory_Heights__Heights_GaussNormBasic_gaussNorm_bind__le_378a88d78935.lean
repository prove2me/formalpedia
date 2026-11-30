-- Prove2me | Theorems.hex_f2.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_GaussNormBasic_gaussNorm_bind__le_378a88d78935
-- name    : P2M_GroundTheory_Heights__Heights_GaussNormBasic_gaussNorm_bind__le_378a88d78935
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T03:25:10.462257+00:00
-- url     : https://prove2.me/theorems/f2d684c4-6282-457a-823a-c6d45b729161
-- title:
--   P2 M Ground Theory Heights  Heights Gauss Norm Basic gauss Norm bind  le 378a88d78935: P2 M Ground Theory Heights  Heights Gauss Norm Basic gauss Norm bind  le 378a88d78935
-- statement:
--   The P2 M Ground Theory Heights  Heights Gauss Norm Basic gauss Norm bind  le 378a88d78935 construction uses the P2 M Ground Theory Heights  Heights Gauss Norm Basic gauss Norm bind  le 378a88d78935 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PGaussNormBasic.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PGaussNormBasic.lean#L68-L81

import Mathlib
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_IsProbabilityMeasureSphereLaw
import Definitions.hex_3e.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PGaussNormBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.GaussNormBasic
variable {L : Type*} [NormedField L] [IsUltrametricDist L]

theorem P2M_GroundTheory_Heights__Heights_GaussNormBasic_gaussNorm_bind__le_378a88d78935 {ι κ : Type*} (f : ι → MvPolynomial κ L)
    (hf : ∀ i, gaussNormOf (normAbv L) (f i) ≤ 1) (g : MvPolynomial ι L) :
    gaussNormOf (normAbv L) (bind₁ f g) ≤ gaussNormOf (normAbv L) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«GaussNormBasic».«gaussNorm_bind₁_le» := P2M_GroundTheory_Heights__Heights_GaussNormBasic_gaussNorm_bind__le_378a88d78935
