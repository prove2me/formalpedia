-- Prove2me | Theorems.hex_fa.hex_42.Thm_APFB07a_Foundation_serves_union_iff
-- name    : APFB07a.Foundation.serves_union_iff
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-01T22:26:26.468454+00:00
-- url     : https://prove2.me/theorems/fa42e62c-e211-516e-9bdd-5d2573143bc5
-- title:
--   Serves union iff
-- statement:
--   One fixed protocol serves S union T if and only if it serves S and serves T, with service defined task by task using maintained sufficient support and actual use. Separate existence of a protocol for S and one for T does not imply existence of a protocol for their union.
-- source:
--   Sib v44 Theorems/Thm_APFB06_overlapping_families.lean:50

import Definitions.hex_67.hex_b0.Def_APF_B06_DeclaredInput
import Definitions.hex_da.hex_89.Def_APFB06_ExtensionalJoint
import Theorems.hex_8c.hex_73.Thm_APFPaper5_K1_bill_of_repeated_draw
import Theorems.hex_ef.hex_1c.Thm_APFPaper5_K1_repeated_draw_bounded

set_option autoImplicit false

theorem APFB07a.Foundation.serves_union_iff {D P Record : Type*} [DecidableEq D] (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (S T : Finset D) (p : P) :
    APFB06.Serves maintained sufficient usesToRealize p (S ∪ T) ↔
      APFB06.Serves maintained sufficient usesToRealize p S ∧
        APFB06.Serves maintained sufficient usesToRealize p T := by sorry
