-- Prove2me | Theorems.hex_e2.hex_f8.Thm_GlobalTheory_T_const_mem_bounded_adeles
-- name    : GlobalTheory.T.const_mem_bounded_adeles
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:25:37.258898+00:00
-- url     : https://prove2.me/theorems/e2f87a51-e2d8-5f95-8978-c68632e31610
-- title:
--   T: const mem bounded adeles
-- statement:
--   The T construction uses the const mem bounded adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstMemBoundedAdelesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstMemBoundedAdelesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_77.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstMemBoundedAdeles
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstMemBoundedAdelesStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.const_mem_bounded_adeles : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type) (e : E), (fun _ : ι => inclR (F := F) (AF F) e) ∈ Bdd F E ι := by sorry
