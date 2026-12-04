-- Prove2me | Theorems.hex_dd.hex_88.Thm_P2M_Formalism_L2_SG_Pf_LocFacts_unitPart_mem__529dbb2f6d28
-- name    : P2M_Formalism_L2_SG_Pf_LocFacts_unitPart_mem__529dbb2f6d28
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:22:20.49215+00:00
-- url     : https://prove2.me/theorems/dd88b8c7-581f-587c-81dd-259e89aac0f8
-- title:
--   P2 M Formalism L2 SG Pf Loc Facts unit Part mem  529dbb2f6d28: P2 M Formalism L2 SG Pf Loc Facts unit Part mem  529dbb2f6d28
-- statement:
--   The P2 M Formalism L2 SG Pf Loc Facts unit Part mem  529dbb2f6d28 construction uses the P2 M Formalism L2 SG Pf Loc Facts unit Part mem  529dbb2f6d28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocFacts.lean#L224-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocFacts.lean#L224-L254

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
open PI.CntNotIntW
variable {D : D7}
attribute [local instance] LocCP.factRes
variable (p : PlF D)

theorem P2M_Formalism_L2_SG_Pf_LocFacts_unitPart_mem__529dbb2f6d28 : (D.s.atP p).ιE (uP p : D.host.E) ∈ (D.s.atP p).O := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocFacts».«unitPart_mem₂» := P2M_Formalism_L2_SG_Pf_LocFacts_unitPart_mem__529dbb2f6d28
