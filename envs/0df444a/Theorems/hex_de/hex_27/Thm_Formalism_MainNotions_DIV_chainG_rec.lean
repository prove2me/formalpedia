-- Prove2me | Theorems.hex_de.hex_27.Thm_Formalism_MainNotions_DIV_chainG_rec
-- name    : Formalism.MainNotions.DIV.chainG_rec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:50:27.466942+00:00
-- url     : https://prove2.me/theorems/de27aef8-5de9-5511-ae69-db8126b7acfd
-- title:
--   DIV: chain G rec
-- statement:
--   The DIV construction uses the chain G rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L113-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L113-L130

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.chainG_rec (D : D7) (L : SizeData₂ D) (EX : ErrX D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : ThetaNormsAndLinks.Loc8 X)
    (Y : BoundaryLocalData.Prov D X.P6) (K : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp)
    (Ch Ah Cq Aq C2h A2 CR Bx CT A ka CRd C1 C2 C3 CA CD : ℝ) (hCRd : 2 ≤ CRd)
    (s08b : WeightFamilies.Stmt L X.B K.CG K.AG K.CL K.AL K.CRm H.CK Ch Ah Cq Aq)
    (s08 : WeightAlgebra.Stmt L X.W K H Ch Ah Cq Aq C2h A2 CR Bx CT A)
    (s66b : BoundaryLocalData.Stmt D X.P6 Y ka)
    (sIn : ThetaNormsAndLinks.Stmt D L X Z H C2h A2 CR CT CRd)
    (s18 : LiftErrorLocal.Stmt D L EX X H C2h A2 CR CT CRd C1 C2 C3 CA CD)
    (a1 : WeightAlgebra.adm1 X.B) (a2 : WeightAlgebra.adm2 L X.W H.CA H.C1 H.A1 K.CG K.AG) (a3 : WeightAlgebra.adm3 L X.W H.CA K.Cf K.Af)
    (a4 : WeightAlgebra.ArchimedeanSignatureMatching L X.W H.CA H.C1 H.A1 K.CW K.AW) (b3 : WeightFamilies.adm3 X.B) (bB : WeightFamilies.TransferenceTheoremCond) (bC : WeightFamilies.ChowlaSelbergPeriod L)
    (a66 : BoundaryLocalData.admitted D X.P6 Y)
    (lv : ThetaNormLinkHypotheses D L X Z H C2h A2 CR CT CRd)
    (a7 : LiftErrorLocal.adm7 D X) (a8 : LiftErrorLocal.adm8 D X) (a9 : LiftErrorLocal.adm9 D X) (a12 : LiftErrorLocal.adm12 D) :
    WeightAlgebra.Conclusion1 L X.W H C2h A2 CR CT ∧ ThetaNormsAndLinks.Conclusion₂ D L X H C2h A2 CR CT CRd ∧ LiftErrorLocal.Conclusion₂ D L EX X CRd C1 C2 C3 CA CD := by sorry
