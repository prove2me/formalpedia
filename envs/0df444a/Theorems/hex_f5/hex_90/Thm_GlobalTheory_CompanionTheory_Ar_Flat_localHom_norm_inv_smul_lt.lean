-- Prove2me | Theorems.hex_f5.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Flat_localHom_norm_inv_smul_lt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.localHom_norm_inv_smul_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:20:39.265094+00:00
-- url     : https://prove2.me/theorems/f59042c5-6af4-4b49-8f44-02ed3b03f12e
-- title:
--   Flat: local Hom norm inv smul lt
-- statement:
--   The Flat construction uses the local Hom norm inv smul lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IdealSheafComapIdealAffineOpenOfIsAffine.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IdealSheafComapIdealAffineOpenOfIsAffine.lean#L31-L35

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type*} [CommGroup A]
  {ρ : ℝ} {e₀ : V → A}

theorem GlobalTheory.CompanionTheory.Ar.Flat.localHom_norm_inv_smul_lt (z : V) {N : ℕ} (hN : 0 < N) (hz : ‖z‖ < N * ρ) :
    ‖(N : ℝ)⁻¹ • z‖ < ρ := by sorry
