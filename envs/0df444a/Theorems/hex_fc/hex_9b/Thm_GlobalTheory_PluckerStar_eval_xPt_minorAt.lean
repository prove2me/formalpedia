-- Prove2me | Theorems.hex_fc.hex_9b.Thm_GlobalTheory_PluckerStar_eval_xPt_minorAt
-- name    : GlobalTheory.PluckerStar.eval_xPt_minorAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:29:45.853241+00:00
-- url     : https://prove2.me/theorems/fc9b2f2c-00ae-57d2-8ff6-8e370da0f3e8
-- title:
--   Plucker Star: eval x Pt minor At
-- statement:
--   The Plucker Star construction uses the eval x Pt minor At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplementaryMinorMapRealPlaces.lean#L120-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplementaryMinorMapRealPlaces.lean#L120-L128

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_34.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplTupBijective
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDetCharInvariantsLeSpanProdMaximalMinors
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluckerMinorsProportional
import Definitions.hex_c1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryMinorMapRealPlaces
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PluckerStar
open MvPolynomial Matrix
variable {a a' : ℕ}
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.PluckerStar.eval_xPt_minorAt (h : a + a' = a + a') (N : ι → Matrix (Fin (a + a')) (Fin (a + a')) ℂ) (τ : ι)
    (hN : (N τ).det ≠ 0) (s : {s : Fin a → Fin (a + a') // StrictMono s}) :
    eval (xPt N) (GlobalTheory.MinorFrame.minorAt τ s.1) =
      ((Equiv.Perm.sign (joinPerm h s) : ℤ) : ℂ) * ((N τ).det)⁻¹ *
        eval (yPt N) (GlobalTheory.MinorFrame.minorAt τ (GlobalTheory.BotMatch.complSub h s).1) := by sorry
