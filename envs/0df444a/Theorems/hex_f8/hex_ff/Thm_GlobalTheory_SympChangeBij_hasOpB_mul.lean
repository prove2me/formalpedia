-- Prove2me | Theorems.hex_f8.hex_ff.Thm_GlobalTheory_SympChangeBij_hasOpB_mul
-- name    : GlobalTheory.SympChangeBij.hasOpB_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:04:49.551576+00:00
-- url     : https://prove2.me/theorems/f8ff6e84-d2c3-5a2f-bea1-0bdbcadc9e8c
-- title:
--   Symp Change Bij: has Op B mul
-- statement:
--   The Symp Change Bij construction uses the has Op B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOpBOfMemClosure.lean#L52-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOpBOfMemClosure.lean#L52-L77

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_12.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOpBOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympChangeBij
open GlobalTheory.SympChange
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [NumberField F]

theorem GlobalTheory.SympChangeBij.hasOpB_mul {ψ : AddChar (AF F) ℂ} {G G' : Matrix (κ ⊕ κ) (κ ⊕ κ) F} (hG : HasOpB ψ G) (hG' : HasOpB ψ G') :
    HasOpB ψ (G * G') := by sorry
