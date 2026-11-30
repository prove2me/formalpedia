-- Prove2me | Theorems.hex_de.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Frames_exists_dual_ext
-- name    : GlobalTheory.CompanionTheory.Ar.Frames.exists_dual_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:56:12.638409+00:00
-- url     : https://prove2.me/theorems/de3608f5-b6f3-47b6-9d07-b04942e0ae5b
-- title:
--   Frames: exists dual ext
-- statement:
--   The Frames construction uses the exists dual ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeSpanProjectionBound.lean#L26-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeSpanProjectionBound.lean#L26-L57

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Frames
open GlobalTheory.CompanionTheory.Ar
variable {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {i : Ω₀ →+* Ω} {Li Li₀ : Type} [AddCommGroup Li] [Module Ω Li]
  [AddCommGroup Li₀] [Module Ω₀ Li₀] {ι : Li₀ →+ Li}

theorem GlobalTheory.CompanionTheory.Ar.Frames.exists_dual_ext (h : IsExtOver i ι) (hs : Submodule.span Ω (Set.range ι) = ⊤)
    (φ : Module.Dual Ω₀ Li₀) : ∃ φ' : Module.Dual Ω Li, ∀ e, φ' (ι e) = i (φ e) := by sorry
