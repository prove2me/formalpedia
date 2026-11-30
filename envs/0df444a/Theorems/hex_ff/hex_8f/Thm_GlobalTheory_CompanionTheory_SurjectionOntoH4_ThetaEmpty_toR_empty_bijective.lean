-- Prove2me | Theorems.hex_ff.hex_8f.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ThetaEmpty_toR_empty_bijective
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaEmpty.toR_empty_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:41.197423+00:00
-- url     : https://prove2.me/theorems/ff8f78a6-de30-542f-8141-d9f6aaf3bc57
-- title:
--   Theta Empty: to R empty bijective
-- statement:
--   The Theta Empty construction uses the to R empty bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartEmptyBaseChange.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartEmptyBaseChange.lean#L11-L15

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyEqPolyEquiv
import Definitions.hex_b2.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartEmptyBaseChange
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaEmpty
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaEmpty.toR_empty_bijective {K : Type} [Field K] {n d : ℕ} {A : Type} [CommRing A] [Algebra K A]
    (C : ChartRings K A n d) : Function.Bijective (toR C ∅) := by sorry
