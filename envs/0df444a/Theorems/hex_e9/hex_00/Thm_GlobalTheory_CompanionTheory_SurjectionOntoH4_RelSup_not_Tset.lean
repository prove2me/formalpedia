-- Prove2me | Theorems.hex_e9.hex_00.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_not_Tset
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.not_Tset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:41.302077+00:00
-- url     : https://prove2.me/theorems/e900980b-6f00-5e05-8a01-c06bd04833b8
-- title:
--   Rel Sup: not Tset
-- statement:
--   The Rel Sup construction uses the not Tset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean#L111-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean#L111-L118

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.not_Tset {g : Gam n d} {D : Finset (E n d)} {S : Finset (Fin d)} (hT : Tset g D ⊆ S) {j : Fin d}
    (hj : j ∉ S) : 0 ≤ g (Sum.inr j) ∧ (Sum.inr j ∈ D → 1 ≤ g (Sum.inr j)) := by sorry
