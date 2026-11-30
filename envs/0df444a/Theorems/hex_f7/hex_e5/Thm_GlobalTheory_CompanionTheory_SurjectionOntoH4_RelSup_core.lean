-- Prove2me | Theorems.hex_f7.hex_e5.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_core
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:45.592239+00:00
-- url     : https://prove2.me/theorems/f7e57bd4-7240-545f-891e-4bcefa94bc1a
-- title:
--   Rel Sup: core
-- statement:
--   The Rel Sup construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean#L91-L109

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.core {S : Finset (Fin d)} (g : Gam n d) {a : ℕ} (w : Fin a → Gam n d)
    (hw : ∀ i, w i ∈ (cone S : AddSubmonoid (Gam n d)))
    (hc : g - ∑ i, w i ∈ (cone S : AddSubmonoid (Gam n d)))
    (hrel : 1 ≤ tdeg (g - ∑ i, w i) ∨ ∃ i k, (S = ∅ ∨ k ∈ S) ∧ w i = oneE (Sum.inr k)) :
    ∃ ω ∈ relOm K (I0 n K S) a, omMap (incl le_top) a ω =
      monL K g • exteriorPower.ιMulti (Lr K n d) a fun i => lam K (w i) := by sorry
