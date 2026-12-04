-- Prove2me | Theorems.hex_fe.hex_a2.Thm_Formalism_L2_SG_Pf_VolPinAsm_Alin_apply
-- name    : Formalism.L2.SG.Pf.VolPinAsm.Alin_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:30:12.273478+00:00
-- url     : https://prove2.me/theorems/fea232db-22f9-531d-b244-d377c0df5215
-- title:
--   Vol Pin Asm: Alin apply
-- statement:
--   The Vol Pin Asm construction uses the Alin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BlkOfOfPtEntry.lean#L452-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BlkOfOfPtEntry.lean#L452-L454

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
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
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1)) (rdc : ℂ)

theorem Formalism.L2.SG.Pf.VolPinAsm.Alin_apply (N : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ) (x : Formalism.L2.SG.RealObj.FreeE w → ℂ)
    (p : Formalism.L2.SG.RealObj.FreeE w) :
    Alin w rdc N x p = rdc ^ (p.1.2.1 - p.1.1.1) * (N⁻¹ * Yhat w rdc x * N) p.1.1 p.1.2 := by sorry
