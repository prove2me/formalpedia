-- Prove2me | Theorems.hex_de.hex_4f.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__mul_d8a6a79c57c0
-- name    : P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__mul_d8a6a79c57c0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:45.304328+00:00
-- url     : https://prove2.me/theorems/de4f0d1d-eb55-5ecc-991a-556c12b86eab
-- title:
--   P2 M Formalism L2 SG Pf Slab NDense Pf JBf  mul d8a6a79c57c0: P2 M Formalism L2 SG Pf Slab NDense Pf JBf  mul d8a6a79c57c0
-- statement:
--   The P2 M Formalism L2 SG Pf Slab NDense Pf JBf  mul d8a6a79c57c0 construction uses the P2 M Formalism L2 SG Pf Slab NDense Pf JBf  mul d8a6a79c57c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabNDenseFin.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabNDenseFin.lean#L162-L164

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
attribute [local instance] starRA

theorem P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__mul_d8a6a79c57c0 : JBf' X * JBf X = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«SlabNDensePf».«JBf'_mul» := P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__mul_d8a6a79c57c0
