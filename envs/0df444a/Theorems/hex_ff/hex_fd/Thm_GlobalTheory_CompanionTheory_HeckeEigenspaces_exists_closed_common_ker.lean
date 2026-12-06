-- Prove2me | Theorems.hex_ff.hex_fd.Thm_GlobalTheory_CompanionTheory_HeckeEigenspaces_exists_closed_common_ker
-- name    : GlobalTheory.CompanionTheory.HeckeEigenspaces.exists_closed_common_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:53:17.057073+00:00
-- url     : https://prove2.me/theorems/fffd062d-e1a9-5ef0-8478-3e1dc487a2d9
-- title:
--   Hecke Eigenspaces: exists closed common ker
-- statement:
--   The Hecke Eigenspaces construction uses the exists closed common ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeEigenfunctionsClosed.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeEigenfunctionsClosed.lean#L10-L20

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_7d.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenfunctionsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.LFun Formalism.UG Formalism.L2.Host PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeEigenspaces

theorem GlobalTheory.CompanionTheory.HeckeEigenspaces.exists_closed_common_ker {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (𝒯 : Set (X →L[ℂ] X)) :
    ∃ Y : Submodule ℂ X, IsClosed (Y : Set X) ∧ ∀ φ, φ ∈ Y ↔ ∀ T ∈ 𝒯, T φ = 0 := by sorry
