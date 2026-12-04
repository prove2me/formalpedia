-- Prove2me | Theorems.hex_f8.hex_67.Thm_GlobalTheory_HatNF_MulRelActual_mkPair_add_mkPair
-- name    : GlobalTheory.HatNF.MulRelActual.mkPair_add_mkPair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:14:54.090586+00:00
-- url     : https://prove2.me/theorems/f8679855-7c63-507f-a16e-9b556a0c1fa8
-- title:
--   Mul Rel Actual: mk Pair add mk Pair
-- statement:
--   The Mul Rel Actual construction uses the mk Pair add mk Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialMultipliersSatisfyNormalFormRelations.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialMultipliersSatisfyNormalFormRelations.lean#L17-L17

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_ae.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPairConstantsPointwiseAdjointBoundedStatement
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EulerDerivMultipliersCommuteCoordOpsStatement
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormEntriesCommutatorMultiplierStatement
import Definitions.hex_bf.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConnectionMulRelOfEntryRelationsStatement
import Definitions.hex_18.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelations
import Theorems.hex_6d.hex_5a.Thm_Formalism_FourierDecayAlt_P_Qx8_mkPair_add_mkPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MulRelActual
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.HatNF.MulRelActual.mkPair_add_mkPair (a b c d : Module.End ℂ V) : Q.mkP a b + Q.mkP c d = Q.mkP (a + c) (b + d) := by sorry
