-- Prove2me | Theorems.hex_f7.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ampleRing_subset_preimRing_64117082578d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ampleRing_subset_preimRing_64117082578d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:37.148614+00:00
-- url     : https://prove2.me/theorems/f7b83699-4e19-583f-9af9-cdb1f9067f5f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ample Ring subset preim Ring 64117082578d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ample Ring subs
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ample Ring subset preim Ring 64117082578d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ample Ring subset preim Ring 64117082578d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L303-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L303-L345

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ampleRing_subset_preimRing_64117082578d (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) (D : Kleiman.AmpleData S x Q) {j : Fin (D.r + 1)} (hj : D.h j ≠ 0) :
    Kleiman.ampleRing Q.toSubSystem D.m (D.h j) ⊆
      (IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j : Set Ω) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ampleRing_subset_preimRing» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ampleRing_subset_preimRing_64117082578d
