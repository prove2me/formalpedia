-- Prove2me | Theorems.hex_f8.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_graphDeg_exp_941c7880ed8a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_graphDeg_exp_941c7880ed8a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:43:54.477402+00:00
-- url     : https://prove2.me/theorems/f885dff3-690b-44b7-83d4-e025fc8fe261
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow graph Deg exp 941c7880ed8a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow graph Deg exp 941c7880
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow graph Deg exp 941c7880ed8a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow graph Deg exp 941c7880ed8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L200-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L200-L203

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_graphDeg_exp_941c7880ed8a (n : ℤ) (k : ℕ) (a b : Ω) :
    a ^ (-(k • graphDeg n) (Sum.inl ())) * b ^ (-(k • graphDeg n) (Sum.inr ())) = (a ^ n * b⁻¹) ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«pow_graphDeg_exp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_graphDeg_exp_941c7880ed8a
