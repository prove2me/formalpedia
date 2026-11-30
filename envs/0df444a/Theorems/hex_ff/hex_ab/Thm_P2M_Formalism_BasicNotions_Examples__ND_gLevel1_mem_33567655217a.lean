-- Prove2me | Theorems.hex_ff.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__ND_gLevel1_mem_33567655217a
-- name    : P2M_Formalism_BasicNotions_Examples__ND_gLevel1_mem_33567655217a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:25:36.68833+00:00
-- url     : https://prove2.me/theorems/ffabeb1c-7424-593a-8a4c-9519698a5de8
-- title:
--   P2 M Formalism Basic Notions Examples  ND g Level1 mem 33567655217a: P2 M Formalism Basic Notions Examples  ND g Level1 mem 33567655217a
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND g Level1 mem 33567655217a construction uses the P2 M Formalism Basic Notions Examples  ND g Level1 mem 33567655217a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialLocalDataRank.lean#L87-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialLocalDataRank.lean#L87-L106

import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_9e.hex_0e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GPlacesExampleNatAct
import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G

theorem P2M_Formalism_BasicNotions_Examples__ND_gLevel1_mem_33567655217a (p : ℕ) (F : (emptyPlaces p).Tup → (emptyPlaces p).Xsp) :
    F ∈ (gLevel1 p).M ↔ ∃ c : ℤ_[3], F = fun _ => c • (1 : (emptyPlaces p).Xsp) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«gLevel1_mem» := P2M_Formalism_BasicNotions_Examples__ND_gLevel1_mem_33567655217a
