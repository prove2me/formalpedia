-- Prove2me | Theorems.hex_e8.hex_3a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_monL_sum
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.monL_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:41.604971+00:00
-- url     : https://prove2.me/theorems/e83a46e0-6201-52e8-9dc4-bc4c08e8eae4
-- title:
--   Rel Sup: mon L sum
-- statement:
--   The Rel Sup construction uses the mon L sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImage.lean#L79-L85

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.monL_sum {a : ℕ} (w : Fin a → Gam n d) : ∏ i, monL K (w i) = monL K (∑ i, w i) := by sorry
