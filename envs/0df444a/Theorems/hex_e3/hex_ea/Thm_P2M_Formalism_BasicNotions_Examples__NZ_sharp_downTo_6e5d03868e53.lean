-- Prove2me | Theorems.hex_e3.hex_ea.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sharp_downTo_6e5d03868e53
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_sharp_downTo_6e5d03868e53
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:07:22.894773+00:00
-- url     : https://prove2.me/theorems/e3ea56d7-0e9d-5681-9002-a10376013a5e
-- title:
--   P2 M Formalism Basic Notions Examples  NZ sharp down To 6e5d03868e53: P2 M Formalism Basic Notions Examples  NZ sharp down To 6e5d03868e53
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ sharp down To 6e5d03868e53 construction uses the P2 M Formalism Basic Notions Examples  NZ sharp down To 6e5d03868e53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L60-L65

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__NZ_sharp_downTo_6e5d03868e53 (μ) (j : ℕ) : (RowSide.sharp D).downTo μ j = D.what₂.downTo μ j := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«sharp_downTo» := P2M_Formalism_BasicNotions_Examples__NZ_sharp_downTo_6e5d03868e53
