-- Prove2me | Theorems.hex_de.hex_26.Thm_LateralTheory_E_LeafObjGluePf_toR_eq
-- name    : LateralTheory.E.LeafObjGluePf.toR_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:12.102775+00:00
-- url     : https://prove2.me/theorems/de2690b7-ed89-56c9-a025-13e041f61937
-- title:
--   Leaf Obj Glue Pf: to R eq
-- statement:
--   The Leaf Obj Glue Pf construction uses the to R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjGluePf.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjGluePf.lean#L14-L17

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

theorem LateralTheory.E.LeafObjGluePf.toR_eq {R R' : Subalgebra k Ω} (h : R ≤ R') : toR R' ≫ incl h = toR R := by sorry
