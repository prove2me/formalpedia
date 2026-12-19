-- Prove2me | Theorems.hex_f8.hex_85.Thm_UpperTheory_V_KernelIndexFullLattice_pvFin_holds
-- name    : UpperTheory.V.KernelIndexFullLattice.pvFin_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:38:27.197593+00:00
-- url     : https://prove2.me/theorems/f885be91-778e-57ac-abb4-5ea23223ffb2
-- title:
--   Kernel Index Full Lattice: pv Fin holds
-- statement:
--   The Kernel Index Full Lattice construction uses the pv Fin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/PvFinHolds.lean#L40-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/PvFinHolds.lean#L40-L69

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_3b.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_HomFin
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_PvFinHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum

theorem UpperTheory.V.KernelIndexFullLattice.pvFin_holds :
    UpperTheory.V.KernelIndexFullLattice.PvFin := by sorry
