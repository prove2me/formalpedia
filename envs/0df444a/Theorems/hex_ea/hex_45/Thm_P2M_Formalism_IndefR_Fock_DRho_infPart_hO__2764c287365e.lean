-- Prove2me | Theorems.hex_ea.hex_45.Thm_P2M_Formalism_IndefR_Fock_DRho_infPart_hO__2764c287365e
-- name    : P2M_Formalism_IndefR_Fock_DRho_infPart_hO__2764c287365e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:09.463423+00:00
-- url     : https://prove2.me/theorems/ea451278-1a2c-5dde-af4f-5f367d956129
-- title:
--   P2 M Formalism Indef R Fock DRho inf Part h O  2764c287365e: P2 M Formalism Indef R Fock DRho inf Part h O  2764c287365e
-- statement:
--   The P2 M Formalism Indef R Fock DRho inf Part h O  2764c287365e construction uses the P2 M Formalism Indef R Fock DRho inf Part h O  2764c287365e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L511-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L511-L515

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)

theorem P2M_Formalism_IndefR_Fock_DRho_infPart_hO__2764c287365e (a y : WO S T) (ha : ∀ i j, infPart D (a i j) = 0) : infPart D (hO S T a y) = 0 := by sorry

alias «Formalism».«IndefR».«Fock».«DRho».«infPart_hO'» := P2M_Formalism_IndefR_Fock_DRho_infPart_hO__2764c287365e
