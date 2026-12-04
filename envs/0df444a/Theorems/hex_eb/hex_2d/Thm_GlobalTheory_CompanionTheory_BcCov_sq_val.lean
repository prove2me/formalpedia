-- Prove2me | Theorems.hex_eb.hex_2d.Thm_GlobalTheory_CompanionTheory_BcCov_sq_val
-- name    : GlobalTheory.CompanionTheory.BcCov.sq_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:37:59.544817+00:00
-- url     : https://prove2.me/theorems/eb2df21f-e6c1-53e7-ad89-92cd07be40fd
-- title:
--   Bc Cov: sq val
-- statement:
--   The Bc Cov construction uses the sq val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilpotentIdentityMorphismCompat.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilpotentIdentityMorphismCompat.lean#L102-L104

import Mathlib
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableCoverCechVanishingStatement
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
import Definitions.hex_04.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompat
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcCov
variable {R R' : Type} [CommRing R] [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R' C'} {σ : R →+* R'}

theorem GlobalTheory.CompanionTheory.BcCov.sq_val (f : SMor Φ Φ' σ) {a b : IdF Φ.A} {a' b' : IdF Φ'.A} (ha : f.Le a a') (hb : f.Le b b') (T : C')
    (v : sqM a b (f.G.obj T)) :
    (show sqM a' b' T from (f.sq ha hb).τ T v).1 = Ideal.quotientMap (b'.S T) (f.ρ T) (fun y hy => hb T y hy) v.1 := by sorry
