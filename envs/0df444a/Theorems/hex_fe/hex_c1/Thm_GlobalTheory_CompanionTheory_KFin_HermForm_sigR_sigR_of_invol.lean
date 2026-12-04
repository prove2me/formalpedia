-- Prove2me | Theorems.hex_fe.hex_c1.Thm_GlobalTheory_CompanionTheory_KFin_HermForm_sigR_sigR_of_invol
-- name    : GlobalTheory.CompanionTheory.KFin.HermForm.sigR_sigR_of_invol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:34:11.085033+00:00
-- url     : https://prove2.me/theorems/fec1821b-82a7-56f3-8761-3722f9bfcd0a
-- title:
--   Herm Form: sig R sig R of invol
-- statement:
--   The Herm Form construction uses the sig R sig R of invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFormHermitianPerfect.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFormHermitianPerfect.lean#L68-L72

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_68.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFormHermitianPerfect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.HermForm
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.CompanionTheory.KFin.HermForm.sigR_sigR_of_invol (hσ : ∀ x, σ (σ x) = x) (t : R ⊗[F] E) : sigR R σ (sigR R σ t) = t := by sorry
