-- Prove2me | Theorems.hex_eb.hex_b4.Thm_PI_MassDataKppVolLemmas_Glob_isOpen_KppH
-- name    : PI.MassDataKppVolLemmas.Glob_isOpen_KppH
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:11:24.407325+00:00
-- url     : https://prove2.me/theorems/ebb417b7-6a66-57b0-a59e-883ab91c2df6
-- title:
--   Mass Data Kpp Vol Lemmas: Glob is Open Kpp H
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Glob is Open Kpp H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/GlobMeasureEqRelIndexMul.lean#L212-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/GlobMeasureEqRelIndexMul.lean#L212-L221

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_bb.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LatticeOfEntriesIntegral
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_CoordFin
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology Filter
open scoped ENNReal TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem PI.MassDataKppVolLemmas.Glob_isOpen_KppH (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized) :
    IsOpen (Glob_KppH X hb hK : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) := by sorry
