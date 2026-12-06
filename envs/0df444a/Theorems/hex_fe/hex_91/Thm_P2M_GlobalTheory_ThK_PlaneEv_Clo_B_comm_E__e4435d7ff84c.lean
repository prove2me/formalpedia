-- Prove2me | Theorems.hex_fe.hex_91.Thm_P2M_GlobalTheory_ThK_PlaneEv_Clo_B_comm_E__e4435d7ff84c
-- name    : P2M_GlobalTheory_ThK_PlaneEv_Clo_B_comm_E__e4435d7ff84c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:30:45.286042+00:00
-- url     : https://prove2.me/theorems/fe91a1c7-f7e3-505a-a55a-62cde6b94842
-- title:
--   P2 M Global Theory Th K Plane Ev Clo B comm E  e4435d7ff84c: P2 M Global Theory Th K Plane Ev Clo B comm E  e4435d7ff84c
-- statement:
--   The P2 M Global Theory Th K Plane Ev Clo B comm E  e4435d7ff84c construction uses the P2 M Global Theory Th K Plane Ev Clo B comm E  e4435d7ff84c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L174-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L174-L183

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {n d d₁ : ℕ} (hd : d = d₁ + 2)
variable (hD : HasDH F (Fin n × Fin d))

theorem P2M_GlobalTheory_ThK_PlaneEv_Clo_B_comm_E__e4435d7ff84c : ∀ T ∈ Balg hd hD, ∀ S ∈ Ealg hd hD, T * S = S * T := by sorry

alias «GlobalTheory».«ThK».«PlaneEv».«Clo».«B_comm_E'» := P2M_GlobalTheory_ThK_PlaneEv_Clo_B_comm_E__e4435d7ff84c
