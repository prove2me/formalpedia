-- Prove2me | Theorems.hex_f7.hex_a7.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_intF_line
-- name    : GlobalTheory.CompanionTheory.RgEisTestSph.intF_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:06:33.525138+00:00
-- url     : https://prove2.me/theorems/f7a70976-3ccd-447d-89a5-d9893a0b2df2
-- title:
--   Rg Eis Test Sph: int F line
-- statement:
--   The Rg Eis Test Sph construction uses the int F line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean#L115-L129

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

theorem GlobalTheory.CompanionTheory.RgEisTestSph.intF_line {ι : Type} [Fintype ι] (v m : ι → 𝔸[k]) (hv : ∀ i, v i ∈ intAd k)
    (hm : ∀ i, m i ∈ intAd k) (h1 : ∑ i, m i * v i = 1) (t : 𝔸[k]) :
    (∀ i, IntF ((t * v i).2)) ↔ IntF t.2 := by sorry
