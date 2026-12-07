-- Prove2me | Theorems.hex_f0.hex_0a.Thm_GlobalTheory_TwistedKernelChar_inf_triv
-- name    : GlobalTheory.TwistedKernelChar.inf_triv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:32:26.568482+00:00
-- url     : https://prove2.me/theorems/f00a23fb-795b-5525-92d3-b1f53f9b0bca
-- title:
--   Twisted Kernel Char: inf triv
-- statement:
--   The Twisted Kernel Char construction uses the inf triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedKernelCharacterIsTameHeckeUnramified.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedKernelCharacterIsTameHeckeUnramified.lean#L26-L42

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_eb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstUpToCenter
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_8b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NotMemOfCoprime
import Definitions.hex_9c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedKernelCharacterIsTameHeckeUnramified
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_5d.hex_c7.Thm_GlobalTheory_QPosCompare_IsForm_inf
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TwistedKernelChar
open NumberField IsDedekindDomain Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.TwistedKernelChar.inf_triv [IsTotallyComplex L] (χ : HChar L) {n : ℕ} (hn : 0 < n) (h : χ.OrderDvd n) (k : Lˣ) : χ.inf k = 1 := by sorry
