-- Prove2me | Theorems.hex_f8.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGen_eq_sub_5fb0d4b9cf90
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGen_eq_sub_5fb0d4b9cf90
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:57.583663+00:00
-- url     : https://prove2.me/theorems/f8681f8f-6095-4297-ac31-90572a23ac22
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span graph Gen eq sub 5fb0d4b9cf90: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span graph Gen eq sub
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span graph Gen eq sub 5fb0d4b9cf90 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span graph Gen eq sub 5fb0d4b9cf90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L128-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L128-L157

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGen_eq_sub_5fb0d4b9cf90 (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s)
    {i : Fin (N + 1)} (hi : x i ≠ 0) :
    Submodule.span (Kleiman.chartRing S x (Kleiman.singleChart hi)) (Set.range fun b => x i ^ (-n) * s b) =
      Q.sub (Kleiman.singleChart hi) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«span_graphGen_eq_sub» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGen_eq_sub_5fb0d4b9cf90
