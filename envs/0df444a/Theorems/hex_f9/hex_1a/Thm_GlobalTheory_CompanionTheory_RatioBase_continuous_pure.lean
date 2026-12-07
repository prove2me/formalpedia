-- Prove2me | Theorems.hex_f9.hex_1a.Thm_GlobalTheory_CompanionTheory_RatioBase_continuous_pure
-- name    : GlobalTheory.CompanionTheory.RatioBase.continuous_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:07.571222+00:00
-- url     : https://prove2.me/theorems/f91a6fdf-561f-522a-869c-6ec75cf63a9e
-- title:
--   Ratio Base: continuous pure
-- statement:
--   The Ratio Base construction uses the continuous pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L279-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L279-L291

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF

theorem GlobalTheory.CompanionTheory.RatioBase.continuous_pure (S : Finset (HeightOneSpectrum (𝓞 F))) {G : Ainf F → ℝ}
    {g w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ} (hG : Continuous G) (hg : ∀ v ∈ S, Continuous (g v)) (hw : Good w) :
    Continuous (PositivityTheory.Rg.Base1.pure S G g w) := by sorry
