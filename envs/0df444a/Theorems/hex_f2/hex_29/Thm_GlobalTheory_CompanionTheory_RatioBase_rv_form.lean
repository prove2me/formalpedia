-- Prove2me | Theorems.hex_f2.hex_29.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_form
-- name    : GlobalTheory.CompanionTheory.RatioBase.rv_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:58.882478+00:00
-- url     : https://prove2.me/theorems/f2293ab5-3697-5678-96ab-f5db261fbcab
-- title:
--   Ratio Base: rv form
-- statement:
--   The Ratio Base construction uses the rv form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L68-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L68-L98

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.CompanionTheory.RatioBase.rv_form {v : HeightOneSpectrum (𝓞 F)} (s : Fv F v) :
    (¬ Ge v 0 s ∧ ∀ e, rv v e s = 0) ∨
      ∃ n : ℕ, (∀ i, Ge v i s ↔ i ≤ n) ∧ ∀ e, rv v e s = ∑ i ∈ Finset.range (n + 1), e ^ i := by sorry
