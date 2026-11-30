-- Prove2me | Theorems.hex_ec.hex_d6.Thm_GlobalTheory_CompanionTheory_SegLayers_exists_longest
-- name    : GlobalTheory.CompanionTheory.SegLayers.exists_longest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:15:11.698851+00:00
-- url     : https://prove2.me/theorems/ecd6a496-4fa4-47e2-9044-18c6dd95a440
-- title:
--   Seg Layers: exists longest
-- statement:
--   The Seg Layers construction uses the exists longest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedLayersHold.lean#L26-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedLayersHold.lean#L26-L41

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_49.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedLayersHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegLayers
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SegLayers.exists_longest {s : Multiset (IrrGL k)} {y : IrrGL k} (hy : y ∈ s) (hc : y.IsCusp) :
    ∃ Γ : Segment k, (∀ x ∈ Γ.carrier, x ∈ s) ∧
      ∀ D : Segment k, (∀ x ∈ D.carrier, x ∈ s) → D.len ≤ Γ.len := by sorry
