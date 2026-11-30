-- Prove2me | Theorems.hex_ed.hex_23.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_gens
-- name    : GlobalTheory.CompanionTheory.AlmostFinite.BS.of_gens
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:03.579829+00:00
-- url     : https://prove2.me/theorems/ed236b6f-4a55-5aa3-90cb-8a7f55fe9d31
-- title:
--   BS: of gens
-- statement:
--   The BS construction uses the of gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean#L125-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean#L125-L156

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
variable {I : Ideal R} {c : R}

theorem GlobalTheory.CompanionTheory.AlmostFinite.BS.of_gens (hI : I.IsPrime) (hc : c ∉ I)
    (hv : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    (hs : ∀ x : R, (∀ n : ℕ, x ∈ Ideal.span {c ^ n} ⊔ I) → x ∈ I) (a : ℕ) :
    ∀ (M : Type w) [AddCommGroup M] [Module R M], (∀ i ∈ I, ∀ x : M, i • x = 0) →
      ∀ g : Fin a → M, Submodule.span R (Set.range g) = ⊤ → BS c M := by sorry
