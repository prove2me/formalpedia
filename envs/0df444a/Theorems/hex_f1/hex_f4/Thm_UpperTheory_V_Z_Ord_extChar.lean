-- Prove2me | Theorems.hex_f1.hex_f4.Thm_UpperTheory_V_Z_Ord_extChar
-- name    : UpperTheory.V.Z.Ord.extChar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:09:19.352122+00:00
-- url     : https://prove2.me/theorems/f1f4ff6b-9f25-5afe-9848-876d0ae676a8
-- title:
--   Ord: ext Char
-- statement:
--   The Ord construction uses the ext Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/OrdinaryJacquetModules/ExtChar.lean#L398-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/OrdinaryJacquetModules/ExtChar.lean#L398-L480

import Definitions.hex_54.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_CoreOrdAlt
import Definitions.hex_9c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalArtinCompNormCompat
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RestrictsExists
import Definitions.hex_74.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_ExtChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne
open GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC GlobalTheory.PRep UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting Vl Resid LamObj UniversalOrdinaryDeterminantRing Pair)
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z UpperTheory.V.Z.Ord
open UpperTheory.V.Z.Ord.ExtensionCharacterAlt GroundTheory.Global.SemiLocal

theorem UpperTheory.V.Z.Ord.extChar :
    GlobalTheory.Mem.LiteralAutomorphy.LitN → ExtChar := by sorry
