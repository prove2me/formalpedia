-- Prove2me | Theorems.hex_f7.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_unit_mul_pow_iff_694e4d6f7ce0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_unit_mul_pow_iff_694e4d6f7ce0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:00.575444+00:00
-- url     : https://prove2.me/theorems/f727f9b5-413c-5055-ba85-2b8c9321b4ed
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization unit mul pow iff 694e4d6f7ce0: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization unit mul pow iff 694e4d6f7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization unit mul pow iff 694e4d6f7ce0 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization unit mul pow iff 694e4d6f7ce0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L36-L50

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_unit_mul_pow_iff_694e4d6f7ce0 {R : Subring Ω} {t : Ω} (ht : t ∈ R) (ht0 : t ≠ 0) (hti : t⁻¹ ∈ R) (u : Ω) (d : ℕ) :
    (u * t ^ d ≠ 0 ∧ (u * t ^ d)⁻¹ ∈ R) ↔ (u ≠ 0 ∧ u⁻¹ ∈ R) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«unit_mul_pow_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_unit_mul_pow_iff_694e4d6f7ce0
