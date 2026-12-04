-- Prove2me | Theorems.hex_e8.hex_81.Thm_GlobalTheory_UnipConj_mem_imLine
-- name    : GlobalTheory.UnipConj.mem_imLine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:44:15.45327+00:00
-- url     : https://prove2.me/theorems/e8819f38-c258-520b-9362-20f8b6a8a5d5
-- title:
--   Unip Conj: mem im Line
-- statement:
--   The Unip Conj construction uses the mem im Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemImLine.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemImLine.lean#L29-L29

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.UnipConj
open GlobalTheory.ThK.UnipDom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipConj.mem_imLine {σ : E →ₐ[F] E} {t : AE F E} : t ∈ imLine σ ↔ t + cA σ t = 0 := by sorry
