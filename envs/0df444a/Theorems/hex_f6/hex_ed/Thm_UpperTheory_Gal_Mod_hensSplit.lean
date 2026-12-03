-- Prove2me | Theorems.hex_f6.hex_ed.Thm_UpperTheory_Gal_Mod_hensSplit
-- name    : UpperTheory.Gal.Mod.hensSplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T03:47:29.897169+00:00
-- url     : https://prove2.me/theorems/f6edad3d-02a7-59c8-b480-8cee776b4fdd
-- title:
--   Mod: hens Split
-- statement:
--   The Mod construction uses the hens Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PHensSplit.lean#L155-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PHensSplit.lean#L155-L219

import Definitions.hex_f6.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_ResClosed
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_a8.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PHensSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open UpperTheory.Gal.TranscendenceTraces (gp pt Wt fib IsWt nwt LocNml)
open UpperTheory.Gal.crystallineComparison (resPt twist PtId)
open UpperTheory.Gal UpperTheory.Gal.Mod

theorem UpperTheory.Gal.Mod.hensSplit :
    HensSplit := by sorry
