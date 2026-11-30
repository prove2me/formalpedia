-- Prove2me | Theorems.hex_e1.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mixedDiff_eq_sum_19f79792e4d4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mixedDiff_eq_sum_19f79792e4d4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:44:33.570227+00:00
-- url     : https://prove2.me/theorems/e1397900-7281-5184-a852-bd9a0ec467a7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mixed Diff eq sum 19f79792e4d4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mixed Diff eq sum 19f79792
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mixed Diff eq sum 19f79792e4d4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mixed Diff eq sum 19f79792e4d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrLenPrimeOfEqFinrank.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrLenPrimeOfEqFinrank.lean#L71-L75

import Mathlib
import Definitions.hex_47.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestAlt
import Definitions.hex_7b.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenRestrictSt
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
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
open MvPolynomial Filter
noncomputable section
universe u w
variable {K : Type*}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mixedDiff_eq_sum_19f79792e4d4 {n : ℕ} (bs : Fin n → K → ℤ) (h : (K → ℤ) → ℤ) (m : K → ℤ) :
    NumbersDVR.mixedDiff bs h m = ∑ T : Finset (Fin n), (-1) ^ T.card * h (m - ∑ i ∈ T, bs i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mixedDiff_eq_sum» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mixedDiff_eq_sum_19f79792e4d4
