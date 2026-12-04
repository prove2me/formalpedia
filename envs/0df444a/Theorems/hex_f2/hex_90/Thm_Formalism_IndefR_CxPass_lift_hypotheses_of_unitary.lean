-- Prove2me | Theorems.hex_f2.hex_90.Thm_Formalism_IndefR_CxPass_lift_hypotheses_of_unitary
-- name    : Formalism.IndefR.CxPass.lift_hypotheses_of_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T12:48:45.980473+00:00
-- url     : https://prove2.me/theorems/f2902fa2-8877-51cb-851c-82494dc7f033
-- title:
--   Cx Pass: lift hypotheses of unitary
-- statement:
--   The Cx Pass construction uses the lift hypotheses of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRangeFamily.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRangeFamily.lean#L93-L103

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
open LevelOperators

theorem Formalism.IndefR.CxPass.lift_hypotheses_of_unitary {s : ℕ} (hok : A3.fam3.Ok3 s) (hK : X.KFormL) (cv : CrdV A3.fam3.amb3)
    (hcv : ∀ j t (x y : A3.fam3.amb3.FL j t), cv.hL j t x y = CSDForm.csumForm (A3.fam3.F.L j t).S x y)
    (hJ : X.JIsoL cv) {gW : ∀ j, Representation ℂ G (X.W j)} (hU : LiftActionUnitary X gW) (hG : LiftGroupEquivariance A3 X gW)
    (j : A3.fam3.base3.J) (t : A3.fam3.base3.Tup) :
    Hyp A3.fam3.base3.v0.embedding (X.jL j t) (A3.fam3.F.L j t).r (fun g => X.opLC j t (Sum.inr g)) (gW j) (X.θ' j t) := by sorry
