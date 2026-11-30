-- Prove2me | Theorems.hex_e2.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_veryAmple_of_forall_eq_zero_72e98b830a66
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_veryAmple_of_forall_eq_zero_72e98b830a66
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:35:02.963769+00:00
-- url     : https://prove2.me/theorems/e2a2d77b-80fd-5c2f-aa70-4fbfcc83c3e5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization very Ample of forall eq zero 72e98b830a66: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization very Ample of f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization very Ample of forall eq zero 72e98b830a66 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization very Ample of forall eq zero 72e98b830a66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L774-L784
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L774-L784

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_veryAmple_of_forall_eq_zero_72e98b830a66 (n : ℤ) {m : ℕ} (s : Fin m → Ω) (hx : ∀ i, x i = 0) :
    IndefiniteRowSideFullHecke.Kleiman2.VeryAmple S (graphVec x s) (graphDeg n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«veryAmple_of_forall_eq_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_veryAmple_of_forall_eq_zero_72e98b830a66
