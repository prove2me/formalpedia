-- Prove2me | Theorems.hex_ec.hex_f0.Thm_LateralTheory_E_LeafObjGluePf_descAt_mono
-- name    : LateralTheory.E.LeafObjGluePf.descAt_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:05:55.863448+00:00
-- url     : https://prove2.me/theorems/ecf0ee82-d61c-5550-8022-d40fa39e7636
-- title:
--   Leaf Obj Glue Pf: desc At mono
-- statement:
--   The Leaf Obj Glue Pf construction uses the desc At mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjGluePf.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjGluePf.lean#L23-L31

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafObjGluePf
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]

theorem LateralTheory.E.LeafObjGluePf.descAt_mono {R R' : Subalgebra k Ω} (h : R ≤ R') {X : Scheme.{0}} {f : X ⟶ Sp Ω}
    (hd : DescAt R f) : DescAt R' f := by sorry
