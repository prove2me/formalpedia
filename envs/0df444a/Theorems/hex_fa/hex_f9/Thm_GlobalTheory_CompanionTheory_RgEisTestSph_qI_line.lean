-- Prove2me | Theorems.hex_fa.hex_f9.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_qI_line
-- name    : GlobalTheory.CompanionTheory.RgEisTestSph.qI_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:21.550277+00:00
-- url     : https://prove2.me/theorems/faf9d684-3951-57b3-9fcf-028a5ee6d97f
-- title:
--   Rg Eis Test Sph: q I line
-- statement:
--   The Rg Eis Test Sph construction uses the q I line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L139-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L139-L152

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

theorem GlobalTheory.CompanionTheory.RgEisTestSph.qI_line {ι : Type} [Fintype ι] (v : ι → 𝔸[k])
    (hv : ∀ w, ∑ i, ‖(adStd k).φ w (v i)‖ ^ 2 = 1) (t : 𝔸[k]) :
    qI (infPartPi (t • v)) = q₀ (homeomorphMixedSpace k t.1) := by sorry
