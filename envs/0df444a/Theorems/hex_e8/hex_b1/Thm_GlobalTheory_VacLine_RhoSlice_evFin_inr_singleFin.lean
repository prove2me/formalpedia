-- Prove2me | Theorems.hex_e8.hex_b1.Thm_GlobalTheory_VacLine_RhoSlice_evFin_inr_singleFin
-- name    : GlobalTheory.VacLine.RhoSlice.evFin_inr_singleFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:45:05.815476+00:00
-- url     : https://prove2.me/theorems/e8b15043-d5a5-5e26-85a1-76c6994d0dfa
-- title:
--   Rho Slice: ev Fin inr single Fin
-- statement:
--   The Rho Slice construction uses the ev Fin inr single Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L35-L37

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSliceFiniteOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open GlobalTheory GlobalTheory.VacLine GlobalTheory.VacLine.RhoSlice
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.VacLine.RhoSlice.evFin_inr_singleFin (v : Pl F) (c : Fv F v) :
    evFin F v (LinearMap.inr F (Ainf F) (Af F) (singleFin v c)) = c := by sorry
