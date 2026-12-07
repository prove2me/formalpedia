-- Prove2me | Theorems.hex_db.hex_99.Thm_PositivityTheory_Rg_BcB_F_Op_adjVal_spec
-- name    : PositivityTheory.Rg.BcB.F.Op.adjVal_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:44.669615+00:00
-- url     : https://prove2.me/theorems/db99da1f-401e-5152-8080-e9f76f2784f0
-- title:
--   Op: adj Val spec
-- statement:
--   The Op construction uses the adj Val spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/LogSizeInv.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/LogSizeInv.lean#L28-L37

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_7c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_LogSizeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Op
attribute [local instance] bsG bsF
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.F.Op.adjVal_spec (h2 : MultAlg) {n : ℕ} (μ : Measure (G n)) [μ.IsHaarMeasure] {M : Mods E n} (k : Kers M)
    (val : InfinitePlace E → Inf n → ℂ) (T : ℝ) (v : InfinitePlace E) (hk : IsMult μ (M v) (k v) (val v) T) :
    IsMult μ (M v) (adjK k v) (adjVal μ k val T v) T ∧
      ∀ χ, IsHerm χ → adjVal μ k val T v χ = starRingEnd ℂ (val v χ) := by sorry
