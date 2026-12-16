-- Prove2me | Theorems.hex_fb.hex_42.Thm_GlobalTheory_Published_abelianDeRhamStructure_crystallineDeRham_of_hypotheses
-- name    : GlobalTheory.Published.abelianDeRhamStructure_crystallineDeRham_of_hypotheses
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:07:23.95541+00:00
-- url     : https://prove2.me/theorems/fb4238a1-1c61-5773-841f-14fdf9da2029
-- title:
--   Published: abelian De Rham Structure crystalline De Rham of hypotheses
-- statement:
--   The Published construction uses the abelian De Rham Structure crystalline De Rham of hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineDeRhamAbelianStructureOfStatements.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineDeRhamAbelianStructureOfStatements.lean#L13-L18

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeOfCrystallineComparison
import Definitions.hex_59.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOfHyp
import Definitions.hex_ab.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineEqDeRhamOfSmoothLiftComparison
import Definitions.hex_77.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHodgeDeRhamOfCrystallineLiftStatement
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamAbelianStructureOfStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.abelianDeRhamStructure_crystallineDeRham_of_hypotheses :
    CrystallineSmoothLift → AbelianHodgeDeRham → AbelianDeRhamStructure ∧ CrystallineDeRham := by sorry
