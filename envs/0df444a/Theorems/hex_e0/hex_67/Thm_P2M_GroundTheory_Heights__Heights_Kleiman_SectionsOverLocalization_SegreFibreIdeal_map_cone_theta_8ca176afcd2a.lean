-- Prove2me | Theorems.hex_e0.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibreIdeal_map_cone_theta_8ca176afcd2a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibreIdeal_map_cone_theta_8ca176afcd2a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:19.936131+00:00
-- url     : https://prove2.me/theorems/e067bd0d-802d-5eb9-911d-215fc5bec9dc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Fibre Ideal map cone theta 8ca176afcd2a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Fibre
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Fibre Ideal map cone theta 8ca176afcd2a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Fibre Ideal map cone theta 8ca176afcd2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftMapMap.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftMapMap.lean#L29-L39

import Mathlib
import Definitions.hex_63.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideSide
import Definitions.hex_ce.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftMapMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreFibreIdeal
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibreIdeal_map_cone_theta_8ca176afcd2a (y : (Σ k, ι k) → Ω) :
    (Polynomial.mapRingHom (mConeMapOver O y).toRingHom).comp (theta ι O) =
      (chi K).comp (mConeMapOver O (segreJoin y)).toRingHom := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreFibreIdeal».«map_cone_theta» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibreIdeal_map_cone_theta_8ca176afcd2a
