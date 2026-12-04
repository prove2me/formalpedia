-- Prove2me | Theorems.hex_eb.hex_cb.Thm_PositivityTheory_SiegelWeilFormula_AStep_blocks_of_inG
-- name    : PositivityTheory.SiegelWeilFormula.AStep.blocks_of_inG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:17:19.797302+00:00
-- url     : https://prove2.me/theorems/ebcb9a63-0b81-5aa4-ac4f-156bbf592e38
-- title:
--   AStep: blocks of in G
-- statement:
--   The AStep construction uses the blocks of in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/WeightFactorDilation.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/WeightFactorDilation.lean#L53-L57

import Definitions.hex_2d.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_CharacterW1TraceExp
import Definitions.hex_03.hex_3a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_WeightFactorDilation
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.AStep.blocks_of_inG {n : ℕ} (a a' : Matrix (Fin n) (Fin n) ℂ) (h : InG (Matrix.fromBlocks a 0 0 a')) : aᴴ * a' = 1 := by sorry
