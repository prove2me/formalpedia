-- Prove2me | Theorems.hex_dd.hex_0e.Thm_LateralTheory_CohomologicalPurity_TubeCut_isPullback_resLE
-- name    : LateralTheory.CohomologicalPurity.TubeCut.isPullback_resLE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:30.386014+00:00
-- url     : https://prove2.me/theorems/dd0efb8b-511b-50b1-8666-983d80bd29cf
-- title:
--   Tube Cut: is Pullback res LE
-- statement:
--   The Tube Cut construction uses the is Pullback res LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAbvPf.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAbvPf.lean#L16-L19

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_ea.hex_18.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAbvPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.isPullback_resLE {Y X : Scheme.{0}} (w : Y ⟶ X) (U : X.Opens) :
    IsPullback (w ⁻¹ᵁ U).ι (w.resLE U (w ⁻¹ᵁ U) le_rfl) w U.ι := by sorry
