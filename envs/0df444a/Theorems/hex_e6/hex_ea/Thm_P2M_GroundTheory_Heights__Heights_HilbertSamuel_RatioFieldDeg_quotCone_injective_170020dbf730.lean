-- Prove2me | Theorems.hex_e6.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_quotCone_injective_170020dbf730
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_quotCone_injective_170020dbf730
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:46:55.76884+00:00
-- url     : https://prove2.me/theorems/e6ea9cd1-3d7a-5ee1-b904-376585f388ca
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg quot Cone injective 170020dbf730: P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg quot Cone injective 170020dbf730
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg quot Cone injective 170020dbf730 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Ratio Field Deg quot Cone injective 170020dbf730 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatioFieldDeg.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatioFieldDeg.lean#L19-L25

import Mathlib
import Definitions.hex_8a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatioFieldDeg
import Definitions.hex_13.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatioFieldDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatioFieldDeg
variable {ι : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_quotCone_injective_170020dbf730 {E : Type} [Field E] (u : ι → E) (I : Ideal (MvPolynomial ι ℤ))
    (hu : coordIdeal ℤ u = I) : Function.Injective (quotCone u I hu) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RatioFieldDeg».«quotCone_injective» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatioFieldDeg_quotCone_injective_170020dbf730
