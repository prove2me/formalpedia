-- Prove2me | Theorems.hex_f3.hex_ef.Thm_PI_VolSemiDirect_W_discHA_of
-- name    : PI.VolSemiDirect.W.discHA_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:05:38.651326+00:00
-- url     : https://prove2.me/theorems/f3efd3d4-9b9d-47c3-8a3e-d18d6a98c676
-- title:
--   W: disc HA of
-- statement:
--   The W construction uses the disc HA of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/EqZeroOfMemNbhdA.lean#L93-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/EqZeroOfMemNbhdA.lean#L93-L153

import Mathlib
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
import Definitions.hex_6f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_EqZeroOfMemNbhdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
  IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct Matrix

theorem PI.VolSemiDirect.W.discHA_of (hT : TensTop) : DiscHA := by sorry
