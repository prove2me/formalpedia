-- Prove2me | Theorems.hex_f7.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiHomogIdeal_mIdealOver_e618b94e41c2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiHomogIdeal_mIdealOver_e618b94e41c2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:35:11.604993+00:00
-- url     : https://prove2.me/theorems/f79c140c-4e56-41c5-bf61-0c9bfeb689ed
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Homog Ideal m Ideal Over e618b94e41c2: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi H
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Homog Ideal m Ideal Over e618b94e41c2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Homog Ideal m Ideal Over e618b94e41c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L69-L79

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiHomogIdeal_mIdealOver_e618b94e41c2 (y : (Σ k, ι k) → Ω) :
    NumbersDVR.IsMultiHomogIdeal (R := S) (mIdealOver S y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isMultiHomogIdeal_mIdealOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiHomogIdeal_mIdealOver_e618b94e41c2
