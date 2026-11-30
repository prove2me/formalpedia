-- Prove2me | Theorems.hex_ea.hex_62.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_ind_apply
-- name    : GlobalTheory.CompanionTheory.RgEisTestSph.ind_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:31.499156+00:00
-- url     : https://prove2.me/theorems/ea62fbbf-71d9-59e3-962e-06490e7fd595
-- title:
--   Rg Eis Test Sph: ind apply
-- statement:
--   The Rg Eis Test Sph construction uses the ind apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L105-L110

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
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
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap ContDiff Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisTestSph
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix PositivityTheory.RgEis
variable {k : Type} [Field k] [NumberField k]
open Classical

theorem GlobalTheory.CompanionTheory.RgEisTestSph.ind_apply (y : 𝔸ᶠ[k]) :
    cosetIndicator (1 : (FractionalIdeal (𝓞 k)⁰ k)ˣ) 0 y = if IntF y then 1 else 0 := by sorry
