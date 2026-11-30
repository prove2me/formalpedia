-- Prove2me | Theorems.hex_fa.hex_e7.Thm_LateralTheory_EtaleFoundations_kum_exists_of
-- name    : LateralTheory.EtaleFoundations.kum_exists_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:09.649138+00:00
-- url     : https://prove2.me/theorems/fae72514-9053-5c23-90a0-cb9a7ac5176b
-- title:
--   Etale Foundations: kum exists of
-- statement:
--   The Etale Foundations construction uses the kum exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumExistsPf.lean#L111-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumExistsPf.lean#L111-L138

import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Definitions.hex_e6.hex_f4.Def_Development_EtaleCohomology_TateTwists_KumExistsPf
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

theorem LateralTheory.EtaleFoundations.kum_exists_of (hK : L_kumT_ex) (hP : L_prim_loc) (hG : L_sec_glue) (hC : L_sch_cls) (hR : L_res_sec) :
    kum_exists := by sorry
