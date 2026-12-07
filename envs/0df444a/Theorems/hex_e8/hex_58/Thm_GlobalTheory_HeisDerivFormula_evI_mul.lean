-- Prove2me | Theorems.hex_e8.hex_58.Thm_GlobalTheory_HeisDerivFormula_evI_mul
-- name    : GlobalTheory.HeisDerivFormula.evI_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:02.960939+00:00
-- url     : https://prove2.me/theorems/e858d25b-4fe0-5557-a61a-552295ae31fe
-- title:
--   Heis Deriv Formula: ev I mul
-- statement:
--   The Heis Deriv Formula construction uses the ev I mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergLineDerivativeEqDirectionalAddPhase.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergLineDerivativeEqDirectionalAddPhase.lean#L23-L23

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ac.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergDerivativeArchimedeanDirectionStatement
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_8b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeEqDirectionalAddPhase
import Theorems.hex_f0.hex_7b.Thm_Formalism_L2_Pj_evI_mul
import Theorems.hex_b1.hex_d0.Thm_GlobalTheory_HeisDeriv_evI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped Classical
noncomputable section
open IsDedekindDomain
open GlobalTheory GlobalTheory.HeisDerivFormula
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeisDerivFormula.evI_mul (a b : AF F) : evI F (a * b) = evI F a * evI F b := by sorry
