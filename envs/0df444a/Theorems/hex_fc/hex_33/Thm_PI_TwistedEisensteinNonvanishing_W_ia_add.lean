-- Prove2me | Theorems.hex_fc.hex_33.Thm_PI_TwistedEisensteinNonvanishing_W_ia_add
-- name    : PI.TwistedEisensteinNonvanishing.W.ia_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:18:24.092659+00:00
-- url     : https://prove2.me/theorems/fc33efca-c4c1-4d2e-ba6c-421283d4a75b
-- title:
--   W: ia add
-- statement:
--   The W construction uses the ia add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/IaDivDown.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/IaDivDown.lean#L36-L41

import Definitions.hex_fe.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_Development
import Definitions.hex_5d.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_UnitCongruentToInteger
import Definitions.hex_3b.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_IaDivDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open PI PI.TwistedEisensteinNonvanishing PI.TwistedEisensteinNonvanishing.W
open Loc LocE
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem PI.TwistedEisensteinNonvanishing.W.ia_add {a b : E} (ha : IntAt P a) (hb : IntAt P b) : IntAt P (a + b) := by sorry
