-- Prove2me | Theorems.hex_ed.hex_12.Thm_P2M_Formalism_L2_SG_Pf_FibreEq_fibreCountEq_of__9f0243547b1a
-- name    : P2M_Formalism_L2_SG_Pf_FibreEq_fibreCountEq_of__9f0243547b1a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:48:50.39999+00:00
-- url     : https://prove2.me/theorems/ed12ef38-e42c-5488-b11e-88611f2e95fc
-- title:
--   P2 M Formalism L2 SG Pf Fibre Eq fibre Count Eq of  9f0243547b1a: P2 M Formalism L2 SG Pf Fibre Eq fibre Count Eq of  9f0243547b1a
-- statement:
--   The P2 M Formalism L2 SG Pf Fibre Eq fibre Count Eq of  9f0243547b1a construction uses the P2 M Formalism L2 SG Pf Fibre Eq fibre Count Eq of  9f0243547b1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FibreCountEqHolds.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FibreCountEqHolds.lean#L72-L74

import Mathlib
import Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
import Definitions.hex_d6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LiftMassCOf
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_e5.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActRow
import Definitions.hex_e2.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AmpIota
import Definitions.hex_59.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCountEqHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreEq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} {u u' : D.what₂.Word}

theorem P2M_Formalism_L2_SG_Pf_FibreEq_fibreCountEq_of__9f0243547b1a (hF : FinX Y) (hIR : Formalism.L2.SG.Pf.SatGramRep.IotaRepC) (hRF : Formalism.L2.SG.Pf.FibreCounting.RowFree Y) :
    Formalism.L2.SG.Pf.KernelOfEmbedding.FibreCountEq hF := by sorry

alias «Formalism».«L2».«SG».«Pf».«FibreEq».«fibreCountEq_of'» := P2M_Formalism_L2_SG_Pf_FibreEq_fibreCountEq_of__9f0243547b1a
