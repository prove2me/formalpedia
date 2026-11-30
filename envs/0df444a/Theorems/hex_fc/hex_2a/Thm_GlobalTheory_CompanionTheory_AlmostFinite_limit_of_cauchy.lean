-- Prove2me | Theorems.hex_fc.hex_2a.Thm_GlobalTheory_CompanionTheory_AlmostFinite_limit_of_cauchy
-- name    : GlobalTheory.CompanionTheory.AlmostFinite.limit_of_cauchy
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:00.091803+00:00
-- url     : https://prove2.me/theorems/fc2ae48d-e452-5831-8157-cec59378f31c
-- title:
--   Almost Finite: limit of cauchy
-- statement:
--   The Almost Finite construction uses the limit of cauchy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean#L189-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean#L189-L241

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
universe w
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.AlmostFinite.limit_of_cauchy {c : R} (hc : IsPrecomplete (Ideal.span {c}) R)
    {M : Type w} [AddCommGroup M] [Module R M] (N : Submodule R M) (hfg : N.FG) (a : ℕ)
    (hN : ∀ x : M, c ^ a • x ∈ N) (x : ℕ → M)
    (hx : ∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) :
    ∃ z : M, ∀ n, ∃ y, z - c ^ a • x n = c ^ n • y := by sorry
