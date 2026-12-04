-- Prove2me | Theorems.hex_fc.hex_c5.Thm_GlobalTheory_CompanionTheory_RelKill_lin_out
-- name    : GlobalTheory.CompanionTheory.RelKill.lin_out
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:00:47.260644+00:00
-- url     : https://prove2.me/theorems/fcc50a1b-465c-51d1-a3ea-81cde5753de2
-- title:
--   Rel Kill: lin out
-- statement:
--   The Rel Kill construction uses the lin out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L240-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormConsMul.lean#L240-L247

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K : Type} [CommRing K]

theorem GlobalTheory.CompanionTheory.RelKill.lin_out {Hr X O : Type*} [AddCommGroup Hr] [Module K Hr] [AddCommGroup X] [Module K X] [AddCommGroup O] [Module K O]
    (i : Hr →ₗ[K] X) (e : O →ₗ[K] X) (N : Submodule K O) (he : Function.Bijective e)
    (hr : ∀ ω, e ω ∈ LinearMap.range i ↔ ω ∈ N) : ∃ g : Hr →ₗ[K] N, ∀ y, e (g y) = i y := by sorry
