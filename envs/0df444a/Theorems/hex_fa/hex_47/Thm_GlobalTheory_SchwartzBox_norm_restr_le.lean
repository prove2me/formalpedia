-- Prove2me | Theorems.hex_fa.hex_47.Thm_GlobalTheory_SchwartzBox_norm_restr_le
-- name    : GlobalTheory.SchwartzBox.norm_restr_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:49:33.867199+00:00
-- url     : https://prove2.me/theorems/fa47a62b-4f30-5f45-bb1d-1ca8f0bc61db
-- title:
--   Schwartz Box: norm restr le
-- statement:
--   The Schwartz Box construction uses the norm restr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpace.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpace.lean#L22-L26

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SchwartzBox

theorem GlobalTheory.SchwartzBox.norm_restr_le (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ → ι) : ‖restr V e‖ ≤ 1 := by sorry
