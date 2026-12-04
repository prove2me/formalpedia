-- Prove2me | Theorems.hex_e9.hex_86.Thm_Formalism_MainNotions_Inhab_rrDef_of_subsingleton
-- name    : Formalism.MainNotions.Inhab.rrDef_of_subsingleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:22.58682+00:00
-- url     : https://prove2.me/theorems/e9860c85-d95b-5a80-9aae-ec0a57b37f55
-- title:
--   Inhab: rr Def of subsingleton
-- statement:
--   The Inhab construction uses the rr Def of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L11-L15

import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain

theorem Formalism.MainNotions.Inhab.rrDef_of_subsingleton (D : D7) [Subsingleton D.div.RR.V] : DV.RRDef D := by sorry
