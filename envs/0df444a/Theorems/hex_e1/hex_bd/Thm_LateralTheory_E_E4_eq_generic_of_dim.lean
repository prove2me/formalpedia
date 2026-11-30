-- Prove2me | Theorems.hex_e1.hex_bd.Thm_LateralTheory_E_E4_eq_generic_of_dim
-- name    : LateralTheory.E.E4.eq_generic_of_dim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:25:45.397785+00:00
-- url     : https://prove2.me/theorems/e1bdbeb5-eb63-566f-8e58-a8480625a4cb
-- title:
--   E4: eq generic of dim
-- statement:
--   The E4 construction uses the eq generic of dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtPf.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtPf.lean#L8-L21

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_f1.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtPf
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
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.eq_generic_of_dim {X : Scheme.{0}} [IsIntegral X] (hd : topologicalKrullDim X ≤ 0) (x : X) :
    x = genericPoint X := by sorry
