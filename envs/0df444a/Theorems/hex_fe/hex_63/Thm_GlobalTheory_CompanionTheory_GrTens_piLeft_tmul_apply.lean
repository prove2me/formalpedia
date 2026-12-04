-- Prove2me | Theorems.hex_fe.hex_63.Thm_GlobalTheory_CompanionTheory_GrTens_piLeft_tmul_apply
-- name    : GlobalTheory.CompanionTheory.GrTens.piLeft_tmul_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:48:04.780632+00:00
-- url     : https://prove2.me/theorems/fe638d26-e0bd-5501-9908-413b12c92874
-- title:
--   Gr Tens: pi Left tmul apply
-- statement:
--   The Gr Tens construction uses the pi Left tmul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingTensorFiltration.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingTensorFiltration.lean#L99-L101

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_22.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingTensorFiltration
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrTens
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing Γ] [Algebra O Γ]
  {I : Ideal A} {γ : DividedPowers I} {m : ℕ} (S : GrSplit O γ m)

theorem GlobalTheory.CompanionTheory.GrTens.piLeft_tmul_apply (n : ∀ i, S.N i) (x : Γ) (i : Fin m) :
    TensorProduct.piLeft O Γ S.N (n ⊗ₜ x) i = n i ⊗ₜ x := by sorry
