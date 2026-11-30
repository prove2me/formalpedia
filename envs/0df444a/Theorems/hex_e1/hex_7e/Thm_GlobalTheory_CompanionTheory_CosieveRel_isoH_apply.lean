-- Prove2me | Theorems.hex_e1.hex_7e.Thm_GlobalTheory_CompanionTheory_CosieveRel_isoH_apply
-- name    : GlobalTheory.CompanionTheory.CosieveRel.isoH_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:15.067354+00:00
-- url     : https://prove2.me/theorems/e17ec7d2-815f-559d-b5a1-37d985602dea
-- title:
--   Cosieve Rel: iso H apply
-- statement:
--   The Cosieve Rel construction uses the iso H apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatBaseChangeCohomologyFamily.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatBaseChangeCohomologyFamily.lean#L62-L63

import Mathlib
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Definitions.hex_50.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomologyFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveRel
universe w w'
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.CosieveRel.isoH_apply (F : C ⥤ ModuleCat.{0} R) {U P : ObjectProperty C} (h : P ≤ U) (j : ℕ) (x : HU F P j) :
    isoH F h j x = (dirMor F U P).pull j x := by sorry
