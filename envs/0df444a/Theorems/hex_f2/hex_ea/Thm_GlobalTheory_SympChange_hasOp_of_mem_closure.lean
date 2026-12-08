-- Prove2me | Theorems.hex_f2.hex_ea.Thm_GlobalTheory_SympChange_hasOp_of_mem_closure
-- name    : GlobalTheory.SympChange.hasOp_of_mem_closure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:43:29.08448+00:00
-- url     : https://prove2.me/theorems/f2ea32f4-fc21-5e7d-8a97-6bafe6f416ce
-- title:
--   Symp Change: has Op of mem closure
-- statement:
--   The Symp Change construction uses the has Op of mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesGoodModel.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesGoodModel.lean#L69-L71

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_ea.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDarbouxCoordinatesCompareStatement
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramifiedStatement
import Definitions.hex_38.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedByElementaryStatement
import Definitions.hex_02.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForLeviMatrixStatement
import Definitions.hex_0f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForUnipotentMatrixStatement
import Definitions.hex_19.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForWeylElementStatement
import Definitions.hex_e7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModel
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
open GlobalTheory GlobalTheory.SympChange
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [NumberField F]

theorem GlobalTheory.SympChange.hasOp_of_mem_closure {ψ : AddChar (AF F) ℂ} (hgen : ∀ G ∈ gens (F := F) (κ := κ), HasOp ψ G) :
    ∀ G ∈ Submonoid.closure (gens (F := F) (κ := κ)), HasOp ψ G := by sorry
