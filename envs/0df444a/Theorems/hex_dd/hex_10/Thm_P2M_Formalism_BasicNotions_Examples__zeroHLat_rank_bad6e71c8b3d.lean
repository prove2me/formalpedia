-- Prove2me | Theorems.hex_dd.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__zeroHLat_rank_bad6e71c8b3d
-- name    : P2M_Formalism_BasicNotions_Examples__zeroHLat_rank_bad6e71c8b3d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:20.778167+00:00
-- url     : https://prove2.me/theorems/dd107e08-2a4c-57d9-ad1c-cc6f9d32b22c
-- title:
--   P2 M Formalism Basic Notions Examples  zero HLat rank bad6e71c8b3d: P2 M Formalism Basic Notions Examples  zero HLat rank bad6e71c8b3d
-- statement:
--   The P2 M Formalism Basic Notions Examples  zero HLat rank bad6e71c8b3d construction uses the P2 M Formalism Basic Notions Examples  zero HLat rank bad6e71c8b3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L301-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L301-L304

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_BasicNotions_Examples__zeroHLat_rank_bad6e71c8b3d : (zeroHLat K).rank = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«zeroHLat_rank» := P2M_Formalism_BasicNotions_Examples__zeroHLat_rank_bad6e71c8b3d
