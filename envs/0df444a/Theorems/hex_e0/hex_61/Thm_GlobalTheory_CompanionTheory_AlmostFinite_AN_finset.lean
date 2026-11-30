-- Prove2me | Theorems.hex_e0.hex_61.Thm_GlobalTheory_CompanionTheory_AlmostFinite_AN_finset
-- name    : GlobalTheory.CompanionTheory.AlmostFinite.AN.finset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:03.453768+00:00
-- url     : https://prove2.me/theorems/e0618d7c-a7b2-592c-b81c-10b172e56f22
-- title:
--   AN: finset
-- statement:
--   The AN construction uses the finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean#L67-L81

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

theorem GlobalTheory.CompanionTheory.AlmostFinite.AN.finset {I : Ideal R} {c : R}
    (hc : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    {A : Submodule R M} (hA : AN c A) (T : Finset M) (hT : ∀ t ∈ T, ∀ i ∈ I, i • t ∈ A) :
    AN c (A ⊔ Submodule.span R (T : Set M)) := by sorry
