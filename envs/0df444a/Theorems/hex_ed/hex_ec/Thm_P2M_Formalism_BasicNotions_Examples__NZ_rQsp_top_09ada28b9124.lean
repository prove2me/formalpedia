-- Prove2me | Theorems.hex_ed.hex_ec.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rQsp_top_09ada28b9124
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_rQsp_top_09ada28b9124
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:57:22.518855+00:00
-- url     : https://prove2.me/theorems/edecd0f8-76e1-4c0c-9493-b2b2b9f5a3a9
-- title:
--   P2 M Formalism Basic Notions Examples  NZ r Qsp top 09ada28b9124: P2 M Formalism Basic Notions Examples  NZ r Qsp top 09ada28b9124
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ r Qsp top 09ada28b9124 construction uses the P2 M Formalism Basic Notions Examples  NZ r Qsp top 09ada28b9124 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L164-L165

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {R : Ranks} (D : Rows.Data R)

theorem P2M_Formalism_BasicNotions_Examples__NZ_rQsp_top_09ada28b9124 {μ} (he : D.eOp μ = LinearMap.id) (hi : Function.Injective (D.iota μ)) : D.Qsp μ = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«rQsp_top» := P2M_Formalism_BasicNotions_Examples__NZ_rQsp_top_09ada28b9124
