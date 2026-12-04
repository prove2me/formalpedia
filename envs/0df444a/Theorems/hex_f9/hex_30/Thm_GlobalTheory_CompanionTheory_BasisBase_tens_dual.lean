-- Prove2me | Theorems.hex_f9.hex_30.Thm_GlobalTheory_CompanionTheory_BasisBase_tens_dual
-- name    : GlobalTheory.CompanionTheory.BasisBase.tens_dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:08:52.496267+00:00
-- url     : https://prove2.me/theorems/f930ea35-27f6-5bca-9e67-8c1cb1cb434a
-- title:
--   Basis Base: tens dual
-- statement:
--   The Basis Base construction uses the tens dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasisBOfBcOn.lean#L77-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasisBOfBcOn.lean#L77-L91

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverFieldStatement
import Definitions.hex_b9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZKApply
import Definitions.hex_06.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPullBasisFiltrationStatement
import Definitions.hex_71.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCoverStatement
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasisBase
universe w w'

theorem GlobalTheory.CompanionTheory.BasisBase.tens_dual {K N V : Type*} {M : Type w} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup V] [Module K V]
    [AddCommGroup M] [Module K M] (e : V →ₗ[K] M) (φ : V →ₗ[K] K) (h : ∀ x, e x = 0 → φ x = 0) {a : ℕ}
    (n : Fin a → N) (b : Fin a → V) (hz : ∑ t, n t ⊗ₜ[K] e (b t) = 0) : ∑ t, φ (b t) • n t = 0 := by sorry
