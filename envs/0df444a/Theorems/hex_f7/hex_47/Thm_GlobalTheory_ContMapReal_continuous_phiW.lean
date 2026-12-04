-- Prove2me | Theorems.hex_f7.hex_47.Thm_GlobalTheory_ContMapReal_continuous_phiW
-- name    : GlobalTheory.ContMapReal.continuous_phiW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:15:13.880279+00:00
-- url     : https://prove2.me/theorems/f747fbea-8866-5ed3-8267-cc9a9cbf19dd
-- title:
--   Cont Map Real: continuous phi W
-- statement:
--   The Cont Map Real construction uses the continuous phi W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUnitaryOneParameterRealPlaceComponent.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUnitaryOneParameterRealPlaceComponent.lean#L18-L19

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryOneParameterRealPlaceComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ContMapReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ContMapReal.continuous_phiW (w : InfinitePlace F) : Continuous (phiW (F := F) w) := by sorry
