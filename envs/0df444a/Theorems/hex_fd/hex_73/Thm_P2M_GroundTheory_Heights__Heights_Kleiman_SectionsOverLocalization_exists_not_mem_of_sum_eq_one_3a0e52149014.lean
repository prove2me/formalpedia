-- Prove2me | Theorems.hex_fd.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_not_mem_of_sum_eq_one_3a0e52149014
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_not_mem_of_sum_eq_one_3a0e52149014
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:46.742134+00:00
-- url     : https://prove2.me/theorems/fd7397fa-7009-50c2-b5c7-d490313839ed
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists not mem of sum eq one 3a0e52149014: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists not mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists not mem of sum eq one 3a0e52149014 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists not mem of sum eq one 3a0e52149014 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L239-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L239-L251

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_not_mem_of_sum_eq_one_3a0e52149014 {T : Subalgebra S Ω} (q : Ideal T) [hq : q.IsPrime] {K : ℕ}
    (a b : Fin K → Ω) (ha : ∀ k, a k ∈ T) (hb : ∀ k, b k ∈ T) (hab : ∑ k, a k * b k = 1) :
    ∃ k, (⟨b k, hb k⟩ : T) ∉ q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_not_mem_of_sum_eq_one» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_not_mem_of_sum_eq_one_3a0e52149014
