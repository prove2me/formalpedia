-- Prove2me | Theorems.hex_ff.hex_c9.Thm_GlobalTheory_KummerEisensteinGalois_map_cmul_hom
-- name    : GlobalTheory.KummerEisensteinGalois.map_cmul_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:17.374446+00:00
-- url     : https://prove2.me/theorems/ffc9dceb-ab47-5b55-9206-6136773782a7
-- title:
--   Kummer Eisenstein Galois: map cmul hom
-- statement:
--   The Kummer Eisenstein Galois construction uses the map cmul hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MapOneDirichlet.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MapOneDirichlet.lean#L12-L14

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_d1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MapOneDirichlet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.KummerEisensteinGalois

theorem GlobalTheory.KummerEisensteinGalois.map_cmul_hom {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (u v : ℕ → K) (n : ℕ) :
    f (cmul u v n) = cmul (fun i => f (u i)) (fun i => f (v i)) n := by sorry
