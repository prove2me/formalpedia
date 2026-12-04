-- Prove2me | Theorems.hex_f0.hex_77.Thm_PositivityTheory_SiegelWeilFormula_KWhit_block_diag_form
-- name    : PositivityTheory.SiegelWeilFormula.KWhit.block_diag_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:25:34.132498+00:00
-- url     : https://prove2.me/theorems/f077fa99-4014-5d76-9466-8370979c7613
-- title:
--   KWhit: block diag form
-- statement:
--   The KWhit construction uses the block diag form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/ParabolicLowerBlockZero.lean#L117-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/ParabolicLowerBlockZero.lean#L117-L125

import Definitions.hex_79.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_WhitKOfSteps
import Definitions.hex_d6.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ParabolicLowerBlockZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.SiegelWeilFormula.KWhit.block_diag_form (c : R →+* R) {κ : Type} [Fintype κ] [DecidableEq κ] (A B D C' : Matrix κ κ R)
    (h : (Matrix.fromBlocks A B 0 D)ᵀ * Matrix.fromBlocks 0 1 C' 0 * (Matrix.fromBlocks A B 0 D).map c =
      Matrix.fromBlocks 0 1 C' 0) :
    (Matrix.fromBlocks A 0 0 D)ᵀ * Matrix.fromBlocks 0 1 C' 0 * (Matrix.fromBlocks A 0 0 D).map c =
      Matrix.fromBlocks 0 1 C' 0 := by sorry
