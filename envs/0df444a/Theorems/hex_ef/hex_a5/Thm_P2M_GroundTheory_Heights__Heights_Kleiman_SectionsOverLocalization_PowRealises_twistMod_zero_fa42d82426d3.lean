-- Prove2me | Theorems.hex_ef.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_twistMod_zero_fa42d82426d3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_twistMod_zero_fa42d82426d3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:02:39.104344+00:00
-- url     : https://prove2.me/theorems/efa5b247-9581-5fc7-901d-4634ce1ad2d3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises twist Mod zero fa42d82426d3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises twi
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises twist Mod zero fa42d82426d3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises twist Mod zero fa42d82426d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L39-L41

import Mathlib
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_1b.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherRest
import Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
import Theorems.hex_c1.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_twistMod_zero_b9603c922eb1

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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_twistMod_zero_fa42d82426d3 (I : Kleiman.Chart x) : Kleiman.twistMod F x 0 I = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PowRealises».«twistMod_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_twistMod_zero_fa42d82426d3
