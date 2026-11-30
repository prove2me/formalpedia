-- Prove2me | Theorems.hex_f7.hex_3a.Thm_LateralTheory_CohomologicalPurity_Bd_LeafDelta_of
-- name    : LateralTheory.CohomologicalPurity.Bd.LeafDelta_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:07.765243+00:00
-- url     : https://prove2.me/theorems/f73aab89-9cda-5f63-a7db-3e54a0219689
-- title:
--   Bd: Leaf Delta of
-- statement:
--   The Bd construction uses the Leaf Delta of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDeltaPf.lean#L71-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDeltaPf.lean#L71-L89

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R} {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R}

theorem LateralTheory.CohomologicalPurity.Bd.LeafDelta_of : LeafDelta := by sorry
