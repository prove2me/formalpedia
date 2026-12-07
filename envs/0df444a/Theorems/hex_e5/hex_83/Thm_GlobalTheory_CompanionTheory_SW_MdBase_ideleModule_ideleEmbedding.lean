-- Prove2me | Theorems.hex_e5.hex_83.Thm_GlobalTheory_CompanionTheory_SW_MdBase_ideleModule_ideleEmbedding
-- name    : GlobalTheory.CompanionTheory.SW.MdBase.ideleModule_ideleEmbedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:47:48.581962+00:00
-- url     : https://prove2.me/theorems/e5836738-3df7-54bc-b856-e39499f3fc6b
-- title:
--   Md Base: idele Module idele Embedding
-- statement:
--   The Md Base construction uses the idele Module idele Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleModuleBaseChangeSq.lean#L50-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleModuleBaseChangeSq.lean#L50-L110

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_ee.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBaseChangeSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.MdBase
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange MeasureTheory.Measure
open scoped ENNReal NNReal NumberField.AdeleRing
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GlobalTheory.CompanionTheory.SW.MdBase.ideleModule_ideleEmbedding (x : IdeleGroup K) :
    (IdeleGroup.ideleModule L (ideleEmbedding K L x) : ℝ) =
      (IdeleGroup.ideleModule K x : ℝ) ^ Module.finrank K L := by sorry
