-- Prove2me | Theorems.hex_e6.hex_90.Thm_PositivityTheory_Rg_BcB_F_FA_MatrixConvolutionPowers_dg_mul_left
-- name    : PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers.dg_mul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:35:04.704737+00:00
-- url     : https://prove2.me/theorems/e6902f70-f031-571c-9807-456a7cfc1182
-- title:
--   Matrix Convolution Powers: dg mul left
-- statement:
--   The Matrix Convolution Powers construction uses the dg mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LocalActionPowers/PfmpowAlg.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LocalActionPowers/PfmpowAlg.lean#L124-L131

import Definitions.hex_89.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_PfmpowLoc
import Definitions.hex_53.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_PfmpowLev
import Definitions.hex_48.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_PfmpowAlg
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers
set_option linter.unusedSectionVars false
attribute [local instance] borelG borelF borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)]

theorem PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers.dg_mul_left (V : ∀ w : Pl E, Subgroup (GLw a w × GLw b w)) (w : Pl E) (x : κ w)
    (f : κ w → GLw a w × GLw b w → ℂ) : ∑ z, mconv (dg V w x z) (f z) = mconv (idem (V w)) (f x) := by sorry
