-- Prove2me | Theorems.hex_e9.hex_f1.Thm_GlobalTheory_Chain_IoLift_Scal_comm_mapFactor_of_absIrr
-- name    : GlobalTheory.Chain.IoLift.Scal.comm_mapFactor_of_absIrr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:11:46.609707+00:00
-- url     : https://prove2.me/theorems/e9f1d77b-6559-548b-9319-9c44c018b857
-- title:
--   Scal: comm map Factor of abs Irr
-- statement:
--   The Scal construction uses the comm map Factor of abs Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarOfComm.lean#L63-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarOfComm.lean#L63-L81

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContractMultilinearApply
import Definitions.hex_09.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarOfComm
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.Scal
variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, AddCommGroup (K i)] [∀ i, Module ℂ (K i)]

theorem GlobalTheory.Chain.IoLift.Scal.comm_mapFactor_of_absIrr {G : Type} (i : ι) (a : G → Module.End ℂ (K i)) (ha : AbsIrr a)
    (Φ : Module.End ℂ (⨂[ℂ] i, K i)) (h : ∀ g, Φ ∘ₗ intersection_update_fsHerm_neg_one i (a g) = intersection_update_fsHerm_neg_one i (a g) ∘ₗ Φ)
    (f : Module.End ℂ (K i)) (x : ∀ i, K i) :
    Φ (intersection_update_fsHerm_neg_one i f (PiTensorProduct.tprod ℂ x)) = intersection_update_fsHerm_neg_one i f (Φ (PiTensorProduct.tprod ℂ x)) := by sorry
