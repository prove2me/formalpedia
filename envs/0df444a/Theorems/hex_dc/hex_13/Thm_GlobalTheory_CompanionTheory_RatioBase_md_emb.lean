-- Prove2me | Theorems.hex_dc.hex_13.Thm_GlobalTheory_CompanionTheory_RatioBase_md_emb
-- name    : GlobalTheory.CompanionTheory.RatioBase.md_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:03:12.300891+00:00
-- url     : https://prove2.me/theorems/dc1342b3-403b-54d4-9905-b89cc6cd53e4
-- title:
--   Ratio Base: md emb
-- statement:
--   The Ratio Base construction uses the md emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L366-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L366-L375

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem GlobalTheory.CompanionTheory.RatioBase.md_emb {v : HeightOneSpectrum (𝓞 F)} {u : (Fv F v)ˣ}
    (hu : Valued.v ((u⁻¹ : (Fv F v)ˣ) : Fv F v) = WithZero.exp (-1 : ℤ)) : md (emb v u) = (Ideal.absNorm v.asIdeal : ℝ) := by sorry
