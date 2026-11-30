-- Prove2me | Theorems.hex_e5.hex_0c.Thm_UpperTheory_P2_tri_w
-- name    : UpperTheory.P2.tri_w
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:55.906132+00:00
-- url     : https://prove2.me/theorems/e50cf2c6-e63d-5d02-be74-46c2d801bdb8
-- title:
--   P2: tri w
-- statement:
--   The P2 construction uses the tri w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L255-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L255-L258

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
variable {N p : ℕ} {T : Scheme.{0}}

theorem UpperTheory.P2.tri_w (E : Spc) (N : ℕ) : (prod.fst : E ⨯ Dv N ⟶ E) ≫ triv E N = (prod.snd ≫ Dv.toPGL N) ≫ PGL.pr N := by sorry
