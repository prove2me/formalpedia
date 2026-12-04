-- Prove2me | Theorems.hex_e8.hex_61.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_twisted_log_cocycle_d
-- name    : GlobalTheory.CompanionTheory.OntoFirstChernCocycle.twisted_log_cocycle_d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:20:50.808065+00:00
-- url     : https://prove2.me/theorems/e8615fd9-3a6a-58a3-be1f-34998314d5b3
-- title:
--   Onto First Chern Cocycle: twisted log cocycle d
-- statement:
--   The Onto First Chern Cocycle construction uses the twisted log cocycle d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L133-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L133-L147

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}
variable {Cc : Type 1} [Category.{0} Cc] (g : Cc ⥤ Thick (smFun Y q))
variable {g} {D : E.LineData Y}

theorem GlobalTheory.CompanionTheory.OntoFirstChernCocycle.twisted_log_cocycle_d (Λ : CLiftK g D) (f : CH.Cn (sq (a1 g) (a2 g)) 2)
    (hval : ∀ s, (show sqM (a1 g) (a2 g) _ from f s).1 =
      Ideal.Quotient.mk _ ((Λ.r s : (g.obj (s.obj (Fin.last 2))).B) - 1)) (t : ∀ c, ((HH g).obj c)ˣ)
    (hW : ∀ {c c' : Cc} (φ : c ⟶ c'), ((tw (fun φ => wΛ Λ φ) t φ : ((HH g).obj c')ˣ) : (HH g).obj c') - 1 ∈ (a1 g).S c') :
    CH.d (sq (a1 g) (a2 g)) 1 (dl (a1 g) (a2 g) (fun φ => tw (fun φ => wΛ Λ φ) t φ) hW) = f := by sorry
