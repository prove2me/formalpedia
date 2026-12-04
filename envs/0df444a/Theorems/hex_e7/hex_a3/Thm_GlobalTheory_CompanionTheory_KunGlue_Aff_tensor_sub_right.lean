-- Prove2me | Theorems.hex_e7.hex_a3.Thm_GlobalTheory_CompanionTheory_KunGlue_Aff_tensor_sub_right
-- name    : GlobalTheory.CompanionTheory.KunGlue.Aff.tensor_sub_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:25:55.333338+00:00
-- url     : https://prove2.me/theorems/e7a33f6a-5b22-5ae6-b14c-ed5c3814a59c
-- title:
--   Aff: tensor sub right
-- statement:
--   The Aff construction uses the tensor sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethProductLocalCoords.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethProductLocalCoords.lean#L34-L36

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
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.KunGlue.Aff.tensor_sub_right (M N : Type u) [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Subsingleton N] :
    Subsingleton (M ⊗[R] N) := by sorry
