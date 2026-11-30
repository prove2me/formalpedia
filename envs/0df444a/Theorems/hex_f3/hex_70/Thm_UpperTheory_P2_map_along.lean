-- Prove2me | Theorems.hex_f3.hex_70.Thm_UpperTheory_P2_map_along
-- name    : UpperTheory.P2.map_along
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:22.725688+00:00
-- url     : https://prove2.me/theorems/f370cb34-6b53-5b19-82d9-3c56fbec721a
-- title:
--   P2: map along
-- statement:
--   The P2 construction uses the map along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L113-L115

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E E' : Spc} {p r : ℕ} {T V : Scheme.{0}}

theorem UpperTheory.P2.map_along (f : E ⟶ E') (x : Sx E r T) (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk r) :
    (x.along θ).map f = (x.map f).along θ := by sorry
