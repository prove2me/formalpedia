-- Prove2me | Theorems.hex_e6.hex_3a.Thm_P2M_Formalism_L2_SG_Pf_LocFacts_localForm_add_left__5b8c1fb4f8a9
-- name    : P2M_Formalism_L2_SG_Pf_LocFacts_localForm_add_left__5b8c1fb4f8a9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:19.572932+00:00
-- url     : https://prove2.me/theorems/e63afdd0-0f95-5810-9e68-83b42aff939e
-- title:
--   P2 M Formalism L2 SG Pf Loc Facts local Form add left  5b8c1fb4f8a9: P2 M Formalism L2 SG Pf Loc Facts local Form add left  5b8c1fb4f8a9
-- statement:
--   The P2 M Formalism L2 SG Pf Loc Facts local Form add left  5b8c1fb4f8a9 construction uses the P2 M Formalism L2 SG Pf Loc Facts local Form add left  5b8c1fb4f8a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocFacts.lean#L377-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocFacts.lean#L377-L378

import Mathlib
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_e4.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatSat
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LocFacts
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)

theorem P2M_Formalism_L2_SG_Pf_LocFacts_localForm_add_left__5b8c1fb4f8a9 (x x' y : Vp D p) : LocFacts₂ Z.M p (x + x') y = LocFacts₂ Z.M p x y + LocFacts₂ Z.M p x' y := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocFacts».«localForm_add_left₂» := P2M_Formalism_L2_SG_Pf_LocFacts_localForm_add_left__5b8c1fb4f8a9
