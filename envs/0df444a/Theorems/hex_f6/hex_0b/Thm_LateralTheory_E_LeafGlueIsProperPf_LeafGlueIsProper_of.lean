-- Prove2me | Theorems.hex_f6.hex_0b.Thm_LateralTheory_E_LeafGlueIsProperPf_LeafGlueIsProper_of
-- name    : LateralTheory.E.LeafGlueIsProperPf.LeafGlueIsProper_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:56.648231+00:00
-- url     : https://prove2.me/theorems/f60bf7fb-fb61-5f20-bbb7-7074df6bbcb6
-- title:
--   Leaf Glue Is Proper Pf: Leaf Glue Is Proper of
-- statement:
--   The Leaf Glue Is Proper Pf construction uses the Leaf Glue Is Proper of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueIsProperPf.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueIsProperPf.lean#L52-L58

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Definitions.hex_18.hex_32.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueIsProperPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueIsProperPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] {A B : Subalgebra Ω L} {u : L}

theorem LateralTheory.E.LeafGlueIsProperPf.LeafGlueIsProper_of (hS : LeafGlueSep) (hE : LeafGlueExistence) : LeafGlueIsProper := by sorry
