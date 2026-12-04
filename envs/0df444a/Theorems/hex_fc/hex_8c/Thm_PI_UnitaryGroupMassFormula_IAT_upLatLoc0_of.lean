-- Prove2me | Theorems.hex_fc.hex_8c.Thm_PI_UnitaryGroupMassFormula_IAT_upLatLoc0_of
-- name    : PI.UnitaryGroupMassFormula.IAT.upLatLoc0_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:31:51.732699+00:00
-- url     : https://prove2.me/theorems/fc8c3c0d-8f60-5c00-b344-521a069fa4a9
-- title:
--   IAT: up Lat Loc0 of
-- statement:
--   The IAT construction uses the up Lat Loc0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/UpLatLoc0Of.lean#L84-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/UpLatLoc0Of.lean#L84-L121

import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem PI.UnitaryGroupMassFormula.IAT.upLatLoc0_of (T : Forms0 D u) (hA : AwayLat0 T) : UpLatLoc0 T := by sorry
