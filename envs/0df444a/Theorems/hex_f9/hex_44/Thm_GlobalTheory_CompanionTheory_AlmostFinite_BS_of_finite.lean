-- Prove2me | Theorems.hex_f9.hex_44.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_finite
-- name    : GlobalTheory.CompanionTheory.AlmostFinite.BS.of_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:03.689914+00:00
-- url     : https://prove2.me/theorems/f94449ca-e28d-5871-bbf3-1c80789f1807
-- title:
--   BS: of finite
-- statement:
--   The BS construction uses the of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean#L158-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean#L158-L185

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

theorem GlobalTheory.CompanionTheory.AlmostFinite.BS.of_finite (hfg : I.FG) (hI : I.IsPrime) (hc : c ∉ I)
    (hv : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    (hs : ∀ x : R, (∀ n : ℕ, x ∈ Ideal.span {c ^ n} ⊔ I) → x ∈ I) (s : ℕ) :
    ∀ (M : Type w) [AddCommGroup M] [Module R M], Module.Finite R M →
      (∀ r ∈ I ^ s, ∀ x : M, r • x = 0) → BS c M := by sorry
