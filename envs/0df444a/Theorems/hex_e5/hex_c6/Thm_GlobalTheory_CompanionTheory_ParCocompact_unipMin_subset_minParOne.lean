-- Prove2me | Theorems.hex_e5.hex_c6.Thm_GlobalTheory_CompanionTheory_ParCocompact_unipMin_subset_minParOne
-- name    : GlobalTheory.CompanionTheory.ParCocompact.unipMin_subset_minParOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:33.074414+00:00
-- url     : https://prove2.me/theorems/e5c6cb9f-5e9b-5e01-be9c-53ff2ffe0cc3
-- title:
--   Par Cocompact: unip Min subset min Par One
-- statement:
--   The Par Cocompact construction uses the unip Min subset min Par One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipMinSubsetMinParOne.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipMinSubsetMinParOne.lean#L40-L42

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable {σ J} {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.CompanionTheory.ParCocompact.unipMin_subset_minParOne (X : Matrix (Fin n) (Fin r) E) : unipMin σ J X ⊆ minParOne σ J X := by sorry
