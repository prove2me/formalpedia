-- Prove2me | Theorems.hex_ea.hex_81.Thm_UpperTheory_V_Pr_rankThree_deformationSetup_splitting_condition
-- name    : UpperTheory.V.Pr.rankThree_deformationSetup_splitting_condition
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:06:45.906784+00:00
-- url     : https://prove2.me/theorems/ea814afb-1b57-553c-a727-191daabd4c7a
-- title:
--   Pr: rank Three deformation Setup splitting condition
-- statement:
--   The Pr construction uses the rank Three deformation Setup splitting condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SecondThirdPrimeConditionTransfer.lean#L27-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SecondThirdPrimeConditionTransfer.lean#L27-L96

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_78.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PointEx
import Definitions.hex_b3.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NiceOf
import Definitions.hex_88.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_StableOf
import Definitions.hex_72.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickOf
import Definitions.hex_aa.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.V.Pr.rankThree_deformationSetup_splitting_condition :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [UpperTheory.V.Fr.IsCoef l O] [Algebra ℤ_[l] O] (F : UpperTheory.V.Fr.Frame l (IsLocalRing.ResidueField O)) (T : UpperTheory.V.Pr.Setup F 3), T.SecondThirdPrimeConditionTransfer := by sorry
