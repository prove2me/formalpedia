-- Prove2me | Theorems.hex_eb.hex_74.Thm_GlobalTheory_RefSum_UnramCurveField_exists_field_of_rayField
-- name    : GlobalTheory.RefSum.UnramCurveField.exists_field_of_rayField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:48:17.696765+00:00
-- url     : https://prove2.me/theorems/eb7433ae-ccec-57ef-a386-b9d9b729bcc7
-- title:
--   Unram Curve Field: exists field of ray Field
-- statement:
--   The Unram Curve Field construction uses the exists field of ray Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFieldUnramifiedCurve.lean#L47-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFieldUnramifiedCurve.lean#L47-L101

import Mathlib
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_8e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CurveOverOfRayFieldAny
import Definitions.hex_5e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantTorsionValuesSubsetRayClassField
import Definitions.hex_28.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedAtOfIsUnramifiedInGaloisExtension
import Definitions.hex_cf.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldUnramifiedCurve
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.UnramCurveField
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.FieldSize.RayExistCurve
open scoped IntermediateField

theorem GlobalTheory.RefSum.UnramCurveField.exists_field_of_rayField (hRF : GlobalTheory.NT.RayField) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (n q : ℕ) (hn : 3 ≤ n) (hq : q.Prime) (hqn : ¬ q ∣ n) (hqd : ¬ q ∣ H.d) :
    ∃ (F' : IntermediateField ℚ ℂ) (_ : NumberField F'), ¬ (q : ℤ) ∣ discr F' ∧ GlobalTheory.CompRat.CurveOver H F' n := by sorry
