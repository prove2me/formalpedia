-- Prove2me | Theorems.hex_dc.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_Chevalley_isUnit_of_p__ne_zero_07faee743fb4
-- name    : P2M_GlobalTheory_CompanionTheory_Chevalley_isUnit_of_p__ne_zero_07faee743fb4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:22:07.320988+00:00
-- url     : https://prove2.me/theorems/dc7feaa8-85f0-5331-8758-a22004d057c5
-- title:
--   P2 M Global Theory Companion Theory Chevalley is Unit of p  ne zero 07faee743fb4: P2 M Global Theory Companion Theory Chevalley is Unit of p  ne zero 07faee743fb4
-- statement:
--   The P2 M Global Theory Companion Theory Chevalley is Unit of p  ne zero 07faee743fb4 construction uses the P2 M Global Theory Companion Theory Chevalley is Unit of p  ne zero 07faee743fb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsValuationSubringExtension.lean#L66-L77

import Mathlib
import Definitions.hex_88.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsValuationSubringExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Chevalley
variable {Ω L : Type*} [Field Ω] [Field L]

theorem P2M_GlobalTheory_CompanionTheory_Chevalley_isUnit_of_p__ne_zero_07faee743fb4 {G : Subring (Ω × L)} (hG : Maximal Functional G) (r : G)
    (h : p₂ G r ≠ 0) : IsUnit r := by sorry

alias «GlobalTheory».«CompanionTheory».«Chevalley».«isUnit_of_p₂_ne_zero» := P2M_GlobalTheory_CompanionTheory_Chevalley_isUnit_of_p__ne_zero_07faee743fb4
