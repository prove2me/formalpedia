-- Prove2me | Theorems.hex_e0.hex_2f.Thm_LateralTheory_CohomologicalPurity_Thom_hyp_pull
-- name    : LateralTheory.CohomologicalPurity.Thom.hyp_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:17.148025+00:00
-- url     : https://prove2.me/theorems/e02f1a4a-a360-5164-bad5-b64ded2a37ef
-- title:
--   Thom: hyp pull
-- statement:
--   The Thom construction uses the hyp pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauResPf.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauResPf.lean#L20-L24

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_5e.hex_fd.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauResPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.hyp_pull (h : DivisorNaturality) (q : ℕ) [NeZero q] (d : ℕ) (R : Type) [CommRing R] (hI : Inv q (PR (d + 1) 0 R)) :
    pull _ (pr d R).hom (tw q 1) 2 (hyp q (d + 1) 0 R) = hyp q (d + 1) 1 R := by sorry
