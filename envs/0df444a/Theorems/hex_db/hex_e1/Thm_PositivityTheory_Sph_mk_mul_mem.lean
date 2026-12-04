-- Prove2me | Theorems.hex_db.hex_e1.Thm_PositivityTheory_Sph_mk_mul_mem
-- name    : PositivityTheory.Sph.mk_mul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:53:27.148636+00:00
-- url     : https://prove2.me/theorems/dbe10b20-4c1b-560d-87e4-623178d4c228
-- title:
--   Sph: mk mul mem
-- statement:
--   The Sph construction uses the mk mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L21-L22

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]

theorem PositivityTheory.Sph.mk_mul_mem {H : Subgroup G} (x : G) {b : G} (hb : b ∈ H) : ((x * b : G) : G ⧸ H) = (x : G ⧸ H) := by sorry
