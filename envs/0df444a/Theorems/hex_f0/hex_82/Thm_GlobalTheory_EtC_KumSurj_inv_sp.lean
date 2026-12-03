-- Prove2me | Theorems.hex_f0.hex_82.Thm_GlobalTheory_EtC_KumSurj_inv_sp
-- name    : GlobalTheory.EtC.KumSurj.inv_sp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:22:05.034501+00:00
-- url     : https://prove2.me/theorems/f082f884-c861-58f1-9eff-7be812a6c6e7
-- title:
--   Kum Surj: inv sp
-- statement:
--   The Kum Surj construction uses the inv sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKummerEqOfPicardTorsionFree.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKummerEqOfPicardTorsionFree.lean#L24-L28

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerBoundaryEtaleCohomologyStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassPropertiesStatement
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyCoefficientMapFunctorialAdditiveStatement
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroupStatement
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_82.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKummerEqOfPicardTorsionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumSurj

theorem GlobalTheory.EtC.KumSurj.inv_sp (q : ℕ) (A : Type) [CommRing A] (hq : IsUnit (q : A)) : Inv q (sp A) := by sorry
