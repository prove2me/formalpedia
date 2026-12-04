-- Prove2me | Theorems.hex_e2.hex_1a.Thm_GlobalTheory_RowReal_rowLift_add
-- name    : GlobalTheory.RowReal.rowLift_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:11:27.463484+00:00
-- url     : https://prove2.me/theorems/e21a2c2d-9258-5541-ba34-7b23b0b10b8d
-- title:
--   Row Real: row Lift add
-- statement:
--   The Row Real construction uses the row Lift add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GenPerMultilinear.lean#L231-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GenPerMultilinear.lean#L231-L246

import Mathlib
import Definitions.hex_33.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefPerEqGenPer
import Definitions.hex_0a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPerMultilinear
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.RowReal
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R)
  (t : T) (a : Fin ch.n) (M : Vol ch.G) (d : PureDat ch.G t) (y : (R.HX t).H)

theorem GlobalTheory.RowReal.rowLift_add [DecidableEq (Fin D.R.m)] (Q2 : PolRow ch.G) (i : Fin D.R.m)
    (x x' : PolF D (ch.G.V (.grid i D.R.m)).rank (ch.G.V (.grid ((i : ℕ) + 1) D.R.m)).rank) η
    (h1 : PathConv ch.W M (rowPath T D.R.m D.R.m)
      (rowFam D.R.m D.R.m fun j => ch.W.fock (.chi j D.R.m) (movedVec t ch.S.toGridChoice (d.2 j)) (Function.update Q2 i x j))
      (formGen ch t y η))
    (h2 : PathConv ch.W M (rowPath T D.R.m D.R.m)
      (rowFam D.R.m D.R.m fun j => ch.W.fock (.chi j D.R.m) (movedVec t ch.S.toGridChoice (d.2 j)) (Function.update Q2 i x' j))
      (formGen ch t y η)) :
    rowLift ch t M d y (Function.update Q2 i (x + x')) η =
      rowLift ch t M d y (Function.update Q2 i x) η + rowLift ch t M d y (Function.update Q2 i x') η := by sorry
