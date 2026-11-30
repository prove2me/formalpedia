-- Prove2me | Theorems.hex_f6.hex_ea.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_secOf_mk_5f4291daf27a
-- name    : P2M_Formalism_BasicNotions_Examples__LevelValuationRings_secOf_mk_5f4291daf27a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:25:07.694075+00:00
-- url     : https://prove2.me/theorems/f6ea58cc-e065-58b0-b908-6dd2b1830389
-- title:
--   P2 M Formalism Basic Notions Examples  Level Valuation Rings sec Of mk 5f4291daf27a: P2 M Formalism Basic Notions Examples  Level Valuation Rings sec Of mk 5f4291daf27a
-- statement:
--   The P2 M Formalism Basic Notions Examples  Level Valuation Rings sec Of mk 5f4291daf27a construction uses the P2 M Formalism Basic Notions Examples  Level Valuation Rings sec Of mk 5f4291daf27a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L31-L36

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField QuadraticAlgebra
variable {G : Type} [Group G] [Finite G] (g : G)

theorem P2M_Formalism_BasicNotions_Examples__LevelValuationRings_secOf_mk_5f4291daf27a (T : Set G) (hT : Set.InjOn (fun x => (QuotientGroup.mk x : Quo g)) T) {x : G}
    (hx : x ∈ T) : secOf g T (QuotientGroup.mk x) = x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«LevelValuationRings».«secOf_mk» := P2M_Formalism_BasicNotions_Examples__LevelValuationRings_secOf_mk_5f4291daf27a
