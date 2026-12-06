-- Prove2me | Theorems.hex_db.hex_b0.Thm_GlobalTheory_ArchPure_mk_snd
-- name    : GlobalTheory.ArchPure.mk_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:32:39.490099+00:00
-- url     : https://prove2.me/theorems/dbb064cd-b6cb-53e9-8771-086d69eaa46d
-- title:
--   Arch Pure: mk snd
-- statement:
--   The Arch Pure construction uses the mk snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanThetaLocalAction.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanThetaLocalAction.lean#L22-L22

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_1f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSupportCompactInvarianceStatement
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartitionOfUnitySupportStatement
import Definitions.hex_51.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaLocalAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.ArchPure
open Matrix
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ArchPure.mk_snd (a : Ainf F) (b : Af F) : (mk a b).2 = b := by sorry

attribute [defeq] GlobalTheory.ArchPure.mk_snd
