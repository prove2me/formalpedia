-- Prove2me | Theorems.hex_e0.hex_88.Thm_P2M_GlobalTheory_HomFixMatCond_eq___91b2693141d1
-- name    : P2M_GlobalTheory_HomFixMatCond_eq___91b2693141d1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:48.093924+00:00
-- url     : https://prove2.me/theorems/e0884116-d2c4-4eb9-a29d-0c0a77cd5fc6
-- title:
--   P2 M Global Theory Hom Fix Mat Cond eq   91b2693141d1: P2 M Global Theory Hom Fix Mat Cond eq   91b2693141d1
-- statement:
--   The P2 M Global Theory Hom Fix Mat Cond eq   91b2693141d1 construction uses the P2 M Global Theory Hom Fix Mat Cond eq   91b2693141d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestHomMatrixGeneratesNormalised.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestHomMatrixGeneratesNormalised.lean#L15-L35

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestHomMatrixGeneratesNormalised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixMatCond

theorem P2M_GlobalTheory_HomFixMatCond_eq___91b2693141d1 {Rg : Type} [CommRing Rg] (A : Over (Sp Rg)) {Y : Scheme.{0}} (φ : Y ⟶ A.left)
    (ψ : Y ⟶ (topS Rg ⊗ A).left) (h : ψ ≫ (snd (topS Rg) A).left = φ) : ψ = φ ≫ θ A := by sorry

alias «GlobalTheory».«HomFixMatCond».«eq_θ» := P2M_GlobalTheory_HomFixMatCond_eq___91b2693141d1
