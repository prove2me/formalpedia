-- Prove2me | Theorems.hex_e3.hex_a5.Thm_PI_VolStabS_densOn_of
-- name    : PI.VolStabS.densOn_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:02:52.691511+00:00
-- url     : https://prove2.me/theorems/e3a58526-da17-5497-b814-4a953609bf07
-- title:
--   Vol Stab S: dens On of
-- statement:
--   The Vol Stab S construction uses the dens On of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FibFour.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FibFour.lean#L49-L59

import Mathlib
import Definitions.hex_e0.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibOfTens
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open MeasureTheory Topology
variable {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V] [TopologicalSpace X]
  [MeasurableSpace X]

theorem PI.VolStabS.densOn_of [T2Space X] [OpensMeasurableSpace X] {P : (V → ℝ) → Prop} {μ : Measure V}
    {f : V → Y} {ι : X → Y} {χ : Y → X → ℂ} {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    (h1 : NSPhase P μ f χ ν) (h2 : InvDens P μ f ι χ ν) : DensOn P μ f ι ν := by sorry
