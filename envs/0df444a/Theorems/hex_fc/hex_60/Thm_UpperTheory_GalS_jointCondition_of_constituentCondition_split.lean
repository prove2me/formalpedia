-- Prove2me | Theorems.hex_fc.hex_60.Thm_UpperTheory_GalS_jointCondition_of_constituentCondition_split
-- name    : UpperTheory.GalS.jointCondition_of_constituentCondition_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:32.020293+00:00
-- url     : https://prove2.me/theorems/fc603494-6e5f-5d59-a317-f561b74d92b0
-- title:
--   Gal S: joint Condition of constituent Condition split
-- statement:
--   The Gal S construction uses the joint Condition of constituent Condition split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/JointConditionOfConstituentConditionSplit.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/JointConditionOfConstituentConditionSplit.lean#L14-L17

import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_27.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefficientExtensionDecomposition
import Definitions.hex_bc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLocalCoefficients
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAway
import Definitions.hex_15.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionSetting
import Definitions.hex_6b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionAtGoodPoints
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Definitions.hex_6c.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_JointConditionOfConstituentConditionSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal

theorem UpperTheory.GalS.jointCondition_of_constituentCondition_split (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (hr : GoodR D.nd i r) (h : UpperTheory.GalS.DistinctAbsIrredConstituents D.nd i r) (hS : GlobalTheory.SplitCoef.OSplitAt D i) : AbsIrreducibleDistinct D i r := by sorry
