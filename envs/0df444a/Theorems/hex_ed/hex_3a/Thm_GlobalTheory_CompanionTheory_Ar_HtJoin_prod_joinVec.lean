-- Prove2me | Theorems.hex_ed.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_prod_joinVec
-- name    : GlobalTheory.CompanionTheory.Ar.HtJoin.prod_joinVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:37:26.601905+00:00
-- url     : https://prove2.me/theorems/ed3a8956-5cf0-530b-ace3-7351bd3b0cba
-- title:
--   Ht Join: prod join Vec
-- statement:
--   The Ht Join construction uses the prod join Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L324-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L324-L329

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {K₁ K₂ : Type} {J₁ : K₁ → Type} {J₂ : K₂ → Type} {m : ℕ} {Ω : Type}

theorem GlobalTheory.CompanionTheory.Ar.HtJoin.prod_joinVec [Fintype K₁] [Fintype K₂] [CommMonoid Ω] (a : (Σ k, J₁ k) → Ω) (b : (Σ k, J₂ k) → Ω)
    (w : Fin m → Ω) (c : (k : K₁ ⊕ K₂ ⊕ Unit) → Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k) :
    ∏ k, joinVec a b w ⟨k, c k⟩ =
      (∏ k, a ⟨k, c (.inl k)⟩) * (∏ k, b ⟨k, c (.inr (.inl k))⟩) * w (c (.inr (.inr ()))) := by sorry
