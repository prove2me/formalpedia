-- Prove2me | Theorems.hex_ea.hex_8a.Thm_LateralTheory_CohomologicalPurity_TubeCut_fgt_nat
-- name    : LateralTheory.CohomologicalPurity.TubeCut.fgt_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:30.08714+00:00
-- url     : https://prove2.me/theorems/ea8ad180-987d-5c85-8f3c-4a3cb38b9845
-- title:
--   Tube Cut: fgt nat
-- statement:
--   The Tube Cut construction uses the fgt nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocExcPf.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocExcPf.lean#L59-L63

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_5c.hex_26.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocExcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.fgt_nat (q : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P) (n i : ℤ) (x : Hs q P n i) :
    Hs.fgt q P' n i (Hs.pull q φ n i x) = pull _ φ.right _ _ (Hs.fgt q P n i x) := by sorry
