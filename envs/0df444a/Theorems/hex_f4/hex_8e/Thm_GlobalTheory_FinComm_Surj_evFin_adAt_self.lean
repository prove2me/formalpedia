-- Prove2me | Theorems.hex_f4.hex_8e.Thm_GlobalTheory_FinComm_Surj_evFin_adAt_self
-- name    : GlobalTheory.FinComm.Surj.evFin_adAt_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:52.148043+00:00
-- url     : https://prove2.me/theorems/f48e30e1-bd40-5e1c-ae14-da074fc581ad
-- title:
--   Surj: ev Fin ad At self
-- statement:
--   The Surj construction uses the ev Fin ad At self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalPointModelEval.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalPointModelEval.lean#L16-L18

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_49.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPointModelEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.Surj
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.FinComm.Surj.evFin_adAt_self (v : Pl F) (a : Fv F v) : evFin F v (adAt v a) = a := by sorry
