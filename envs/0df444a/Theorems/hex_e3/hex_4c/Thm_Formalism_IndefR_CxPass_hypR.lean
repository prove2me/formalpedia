-- Prove2me | Theorems.hex_e3.hex_4c.Thm_Formalism_IndefR_CxPass_hypR
-- name    : Formalism.IndefR.CxPass.hypR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:21:47.991805+00:00
-- url     : https://prove2.me/theorems/e34c124a-52bf-5522-9a00-00fa6d489ce8
-- title:
--   Cx Pass: hyp R
-- statement:
--   The Cx Pass construction uses the hyp R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L563-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L563-L573

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m} {X : CxData A.fam.amb}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)} {Zsc : DefSub A.fam.amb → IndefScale A.fam.base}
open LevelOperators

theorem Formalism.IndefR.CxPass.hypR {s : ℕ} (hok : A.fam.Ok s) (hK : X.KFormR) (cv : CrdV A.fam.amb)
    (hcv : ∀ t (x y : A.fam.amb.FR t), cv.hR t x y = CSDForm.csumForm (A.fam.R t).S x y)
    (hJ : X.JIsoR cv) {gE : Representation ℂ G X.EE} (hU : GUnit A X gE) (hG : GEquiv A X gE)
    (t : A.fam.base.Tup) :
    Hyp A.fam.base.v0.embedding (X.jR t) (A.fam.R t).r (fun g => X.opC t (Sum.inr g)) gE (X.Θ t) := by sorry
