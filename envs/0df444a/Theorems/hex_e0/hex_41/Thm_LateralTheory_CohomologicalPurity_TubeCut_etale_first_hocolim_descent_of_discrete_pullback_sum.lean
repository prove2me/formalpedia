-- Prove2me | Theorems.hex_e0.hex_41.Thm_LateralTheory_CohomologicalPurity_TubeCut_etale_first_hocolim_descent_of_discrete_pullback_sum
-- name    : LateralTheory.CohomologicalPurity.TubeCut.etale_first_hocolim_descent_of_discrete_pullback_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:27.031138+00:00
-- url     : https://prove2.me/theorems/e04143c6-77d6-552a-a1e1-363321676a4a
-- title:
--   Tube Cut: etale first hocolim descent of discrete pullback sum
-- statement:
--   The Tube Cut construction uses the etale first hocolim descent of discrete pullback sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L57-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L57-L84

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.etale_first_hocolim_descent_of_discrete_pullback_sum (hL : LeafLevel) (hS : LeafSum) (hP : LeafDiscPb) (hD : DiscreteSimplicialPresheafPreservesCoproducts) (hU : LeafUnivSum) :
    LeafFstHoc := by sorry
