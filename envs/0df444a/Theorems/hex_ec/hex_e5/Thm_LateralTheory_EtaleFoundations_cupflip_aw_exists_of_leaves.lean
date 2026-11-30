-- Prove2me | Theorems.hex_ec.hex_e5.Thm_LateralTheory_EtaleFoundations_cupflip_aw_exists_of_leaves
-- name    : LateralTheory.EtaleFoundations.cupflip_aw_exists_of_leaves
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:04.948607+00:00
-- url     : https://prove2.me/theorems/ece52151-7a4e-4bb4-afb4-dbeacbc27d1e
-- title:
--   Etale Foundations: cupflip aw exists of leaves
-- statement:
--   The Etale Foundations construction uses the cupflip aw exists of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipAwExistsPfCochain.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipAwExistsPfCochain.lean#L67-L69

import Definitions.hex_2b.hex_c7.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.cupflip_aw_exists_of_leaves (hm : cupflip_ev_mk) (hl : cupflip_aw_leibniz) :
    cupflip_aw_exists := by sorry
