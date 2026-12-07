-- Prove2me | Theorems.hex_e7.hex_a7.Thm_GlobalTheory_CompanionTheory_GaugeSpan_bnd_le
-- name    : GlobalTheory.CompanionTheory.GaugeSpan.bnd_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:58.525152+00:00
-- url     : https://prove2.me/theorems/e7a724f7-0276-51ea-b32c-1910e7a9fe5a
-- title:
--   Gauge Span: bnd le
-- statement:
--   The Gauge Span construction uses the bnd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L39-L45

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_d3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpan
open Ad3 Ad3.GP

theorem GlobalTheory.CompanionTheory.GaugeSpan.bnd_le (x y : FiniteAdeleRing (𝓞 ℚ) ℚ) (h : ∀ v : Pl, y v - x v ∈ v.adicCompletionIntegers ℚ) :
    bnd y ≤ bnd x := by sorry
