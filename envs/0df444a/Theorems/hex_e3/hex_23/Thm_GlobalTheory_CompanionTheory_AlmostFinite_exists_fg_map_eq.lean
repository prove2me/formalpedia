-- Prove2me | Theorems.hex_e3.hex_23.Thm_GlobalTheory_CompanionTheory_AlmostFinite_exists_fg_map_eq
-- name    : GlobalTheory.CompanionTheory.AlmostFinite.exists_fg_map_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:37:28.332791+00:00
-- url     : https://prove2.me/theorems/e3237a32-2e9f-584f-b17d-c63a14b63357
-- title:
--   Almost Finite: exists fg map eq
-- statement:
--   The Almost Finite construction uses the exists fg map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean#L116-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean#L116-L124

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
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
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem GlobalTheory.CompanionTheory.AlmostFinite.exists_fg_map_eq {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] (g : M →ₗ[R] M₂)
    {G : Submodule R M₂} (hG : G.FG) (hle : G ≤ LinearMap.range g) :
    ∃ G' : Submodule R M, G'.FG ∧ G'.map g = G := by sorry
