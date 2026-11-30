-- Prove2me | Theorems.hex_f7.hex_47.Thm_LateralTheory_E_RelNormPf_closedAt_of_local
-- name    : LateralTheory.E.RelNormPf.closedAt_of_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:15.108169+00:00
-- url     : https://prove2.me/theorems/f747620d-b3b1-4d27-8946-2a2ef1125fa6
-- title:
--   Rel Norm Pf: closed At of local
-- statement:
--   The Rel Norm Pf construction uses the closed At of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L27-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L27-L48

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf

theorem LateralTheory.E.RelNormPf.closedAt_of_local {X T : Scheme.{0}} (c : X ⟶ T) (hinj : ∀ W, Function.Injective (c.app W))
    (V : T.Opens) (hloc : ∀ x ∈ V, ∃ W, W ≤ V ∧ x ∈ W ∧ ClosedAt c W) : ClosedAt c V := by sorry
