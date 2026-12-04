-- Prove2me | Theorems.hex_f9.hex_87.Thm_P2M_GlobalTheory_SympChangeBij_spAct_one__045ae80e51f6
-- name    : P2M_GlobalTheory_SympChangeBij_spAct_one__045ae80e51f6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:08:20.533618+00:00
-- url     : https://prove2.me/theorems/f987f806-1283-5fe5-9d66-7bbd74785351
-- title:
--   P2 M Global Theory Symp Change Bij sp Act one  045ae80e51f6: P2 M Global Theory Symp Change Bij sp Act one  045ae80e51f6
-- statement:
--   The P2 M Global Theory Symp Change Bij sp Act one  045ae80e51f6 construction uses the P2 M Global Theory Symp Change Bij sp Act one  045ae80e51f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOpBOfMemClosure.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOpBOfMemClosure.lean#L17-L22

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

theorem P2M_GlobalTheory_SympChangeBij_spAct_one__045ae80e51f6 {R : Type} [CommRing R] [Algebra F R] (w : (κ → R) × (κ → R)) :
    spAct (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) F) w = w := by sorry

alias «GlobalTheory».«SympChangeBij».«spAct_one'» := P2M_GlobalTheory_SympChangeBij_spAct_one__045ae80e51f6
