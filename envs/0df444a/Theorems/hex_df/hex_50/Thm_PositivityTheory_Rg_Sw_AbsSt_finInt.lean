-- Prove2me | Theorems.hex_df.hex_50.Thm_PositivityTheory_Rg_Sw_AbsSt_finInt
-- name    : PositivityTheory.Rg.Sw.AbsSt.finInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:15:42.659471+00:00
-- url     : https://prove2.me/theorems/df50f968-e5dd-556f-b325-8d38b6fa0e13
-- title:
--   Abs St: fin Int
-- statement:
--   The Abs St construction uses the fin Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ThSphB.lean#L17-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ThSphB.lean#L17-L50

import Mathlib
import Definitions.hex_f9.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphSt
import Definitions.hex_d6.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw

theorem PositivityTheory.Rg.Sw.AbsSt.finInt {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (hK : IsCompact (univ : Set K)) {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V)
    [FiniteDimensional ℂ W] (v : K → V) (hv : ∀ k, v k ∈ W) (hc : ∀ l : V →ₗ[ℂ] ℂ, Continuous fun k => l (v k))
    (w : K → ℂ) (hw : Continuous w) : ∃ Φ : V, ∀ l : V →ₗ[ℂ] ℂ, l Φ = ∫ k, w k * l (v k) ∂μ := by sorry
