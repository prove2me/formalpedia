-- Prove2me | Theorems.hex_eb.hex_5b.Thm_GlobalTheory_MeanDual_detNorm_embInf
-- name    : GlobalTheory.MeanDual.detNorm_embInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:43:17.84092+00:00
-- url     : https://prove2.me/theorems/eb5bcc5e-7c12-51b6-ab38-bef4fe970193
-- title:
--   Mean Dual: det Norm emb Inf
-- statement:
--   The Mean Dual construction uses the det Norm emb Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L233-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L233-L238

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.MeanDual.detNorm_embInf (γ : GL (Fin j) E) : 0 < detNorm E j (embInf E j γ) := by sorry
