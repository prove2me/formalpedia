-- Prove2me | Theorems.hex_e1.hex_fd.Thm_GlobalTheory_AmpleClsIff_isAmpleCls_cls_iff
-- name    : GlobalTheory.AmpleClsIff.isAmpleCls_cls_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:51.643221+00:00
-- url     : https://prove2.me/theorems/e1fd02e3-4890-502c-a6e4-dadf72924c09
-- title:
--   Ample Cls Iff: is Ample Cls cls iff
-- statement:
--   The Ample Cls Iff construction uses the is Ample Cls cls iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyAmpleClassCechPicardClassIffAmple.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyAmpleClassCechPicardClassIffAmple.lean#L12-L21

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleClassCechPicardClassIffAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleClsIff

theorem GlobalTheory.AmpleClsIff.isAmpleCls_cls_iff : ∀ (K : Type) [Field K] (A : AbVar K) (L : LB A.X.left) (hL : L.IsLB),
    IsAmpleCls (cls L hL) ↔ IsAmpleLB L := by sorry
