-- Prove2me | Theorems.hex_fb.hex_cc.Thm_GlobalTheory_laws_third_to_sixth_of_laws
-- name    : GlobalTheory.laws_third_to_sixth_of_laws
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:49:50.370036+00:00
-- url     : https://prove2.me/theorems/fbcc10c1-d677-5fd0-a232-6d5b9e0c505b
-- title:
--   Global Theory: laws third to sixth of laws
-- statement:
--   The Global Theory construction uses the laws third to sixth of laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/LawsThirdToSixthOfLaws.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/LawsThirdToSixthOfLaws.lean#L15-L20

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_fe.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws3
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniformisationLawsOfBaseChangeLaws
import Definitions.hex_88.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws5
import Definitions.hex_4d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsSixthOfUnifUniq
import Definitions.hex_2d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsThirdToSixthOfLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory

theorem GlobalTheory.laws_third_to_sixth_of_laws :
    Laws → DVR.TwistBaseChangeStatement → Laws3 ∧ Laws4 ∧ Laws5 ∧ Laws6 := by sorry
