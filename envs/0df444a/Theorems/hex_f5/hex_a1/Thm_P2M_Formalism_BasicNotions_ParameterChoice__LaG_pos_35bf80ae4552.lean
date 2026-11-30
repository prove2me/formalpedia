-- Prove2me | Theorems.hex_f5.hex_a1.Thm_P2M_Formalism_BasicNotions_ParameterChoice__LaG_pos_35bf80ae4552
-- name    : P2M_Formalism_BasicNotions_ParameterChoice__LaG_pos_35bf80ae4552
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:49:28.31794+00:00
-- url     : https://prove2.me/theorems/f5a189eb-8c33-5ea3-8d76-b8635487c54d
-- title:
--   P2 M Formalism Basic Notions Parameter Choice  La G pos 35bf80ae4552: P2 M Formalism Basic Notions Parameter Choice  La G pos 35bf80ae4552
-- statement:
--   The P2 M Formalism Basic Notions Parameter Choice  La G pos 35bf80ae4552 construction uses the P2 M Formalism Basic Notions Parameter Choice  La G pos 35bf80ae4552 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L47-L53

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_BasicNotions_ParameterChoice__LaG_pos_35bf80ae4552 (P : ParameterChoice' D L) : 0 < L.LaG := by sorry

alias «Formalism».«BasicNotions».«ParameterChoice'».«LaG_pos» := P2M_Formalism_BasicNotions_ParameterChoice__LaG_pos_35bf80ae4552
