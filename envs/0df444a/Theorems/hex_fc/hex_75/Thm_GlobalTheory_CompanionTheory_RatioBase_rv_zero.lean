-- Prove2me | Theorems.hex_fc.hex_75.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_zero
-- name    : GlobalTheory.CompanionTheory.RatioBase.rv_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:58.798484+00:00
-- url     : https://prove2.me/theorems/fc751318-a792-5d0c-87c6-3338c28a7156
-- title:
--   Ratio Base: rv zero
-- statement:
--   The Ratio Base construction uses the rv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L169-L173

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
open Classical

theorem GlobalTheory.CompanionTheory.RatioBase.rv_zero (v : HeightOneSpectrum (𝓞 F)) (s : Fv F v) : rv v 0 s = if Ge v 0 s then 1 else 0 := by sorry
