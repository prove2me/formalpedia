-- Prove2me | Theorems.hex_f7.hex_24.Thm_LateralTheory_E_LeafObjAffPf_desc_of_iso
-- name    : LateralTheory.E.LeafObjAffPf.desc_of_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:05:47.042973+00:00
-- url     : https://prove2.me/theorems/f7243c0f-076f-4d82-abab-f5465996d306
-- title:
--   Leaf Obj Aff Pf: desc of iso
-- statement:
--   The Leaf Obj Aff Pf construction uses the desc of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjAffPf.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjAffPf.lean#L36-L40

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_a2.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjAffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafObjAffPf

theorem LateralTheory.E.LeafObjAffPf.desc_of_iso (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {X Y : Scheme.{0}}
    (i : X ≅ Y) (g : Y ⟶ Sp Ω) (h : Desc k g) : Desc k (i.hom ≫ g) := by sorry
