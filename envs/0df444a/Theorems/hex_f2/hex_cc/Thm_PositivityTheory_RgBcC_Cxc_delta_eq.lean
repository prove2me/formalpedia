-- Prove2me | Theorems.hex_f2.hex_cc.Thm_PositivityTheory_RgBcC_Cxc_delta_eq
-- name    : PositivityTheory.RgBcC.Cxc.delta_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:20:09.993126+00:00
-- url     : https://prove2.me/theorems/f2ccea3c-0bea-5de2-9fe5-8721218106c8
-- title:
--   Cxc: delta eq
-- statement:
--   The Cxc construction uses the delta eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/DeterminantPowerSmoothness/GtCharZero.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/DeterminantPowerSmoothness/GtCharZero.lean#L31-L34

import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Definitions.hex_2a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_GtCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory.ChartRestriction.TR.Weyl (gtChar alt delta wden interl wsum)
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxc
open PositivityTheory.RgTw (Mat)
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxc.delta_eq (j : Fin n) : delta n j = ((n - 1 - (j : ℕ) : ℕ) : ℤ) := by sorry
