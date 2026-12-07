-- Prove2me | Theorems.hex_e4.hex_8c.Thm_GlobalTheory_HoweLocal_liftE_compFin_of_at
-- name    : GlobalTheory.HoweLocal.liftE_compFin_of_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:49.083371+00:00
-- url     : https://prove2.me/theorems/e48c0ac8-85e4-563f-9b0d-744814efff09
-- title:
--   Howe Local: lift E comp Fin of at
-- statement:
--   The Howe Local construction uses the lift E comp Fin of at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftECompFinOfAt.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftECompFinOfAt.lean#L129-L133

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_ed.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocCoLocDarboux
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HoweLocal.liftE_compFin_of_at (v : Pl F) {z : AE F E} (hz : At (evFin F v) z) : liftE v (compFin F E v z) = z := by sorry
