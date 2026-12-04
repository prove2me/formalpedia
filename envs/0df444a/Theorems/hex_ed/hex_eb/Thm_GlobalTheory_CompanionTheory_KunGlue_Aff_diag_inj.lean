-- Prove2me | Theorems.hex_ed.hex_eb.Thm_GlobalTheory_CompanionTheory_KunGlue_Aff_diag_inj
-- name    : GlobalTheory.CompanionTheory.KunGlue.Aff.diag_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:25:55.482602+00:00
-- url     : https://prove2.me/theorems/edebbd9b-5d05-5ba0-8518-358de342a41a
-- title:
--   Aff: diag inj
-- statement:
--   The Aff construction uses the diag inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethProductLocalCoords.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethProductLocalCoords.lean#L88-L90

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_57.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TensorSubRight
import Definitions.hex_b6.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.Aff
universe u w
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.KunGlue.Aff.diag_inj (c : ℕ) : Function.Injective (diag c) := by sorry
