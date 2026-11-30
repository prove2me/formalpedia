-- Prove2me | Theorems.hex_e3.hex_5b.Thm_GlobalTheory_CatH_DSq_face_face_apply
-- name    : GlobalTheory.CatH.DSq.face_face_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:43:51.769927+00:00
-- url     : https://prove2.me/theorems/e35be71e-f641-5555-8df0-11f39d0f305d
-- title:
--   DSq: face face apply
-- statement:
--   The DSq construction uses the face face apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FaceFaceApply.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FaceFaceApply.lean#L34-L43

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory
universe v u
open GlobalTheory GlobalTheory.CatH GlobalTheory.CatH.DSq
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{0} R)

theorem GlobalTheory.CatH.DSq.face_face_apply {n : ℕ} (s : ComposableArrows C (n + 2)) (f : Cn F n) (j : Fin (n + 3)) (i : Fin (n + 2)) :
    (F.map (toLast j s)).hom ((F.map (toLast i (face j s))).hom (f (face i (face j s)))) =
      term F s f (j.succAbove ∘ i.succAbove)
        ((Fin.strictMono_succAbove j).monotone.comp (Fin.strictMono_succAbove i).monotone) := by sorry
