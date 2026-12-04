-- Prove2me | Theorems.hex_e0.hex_8b.Thm_GlobalTheory_PullHaarW_UW_sub_range
-- name    : GlobalTheory.PullHaarW.UW_sub_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:53.77438+00:00
-- url     : https://prove2.me/theorems/e08b0f1c-6ffd-5dec-8b90-e451dba03eb0
-- title:
--   Pull Haar W: UW sub range
-- statement:
--   The Pull Haar W construction uses the UW sub range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarMeasureBesselUnitaryEqPullbackProduct.lean#L139-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarMeasureBesselUnitaryEqPullbackProduct.lean#L139-L153

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_94.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarMeasureBesselUnitaryEqPullbackProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PullHaarW
open Formalism.L2.SG.RealObj
open Formalism.L2.SG.RealObj.InfCut.ProductExactness
variable {D : D7} {X : HidaSetting D}

theorem GlobalTheory.PullHaarW.UW_sub_range (C : Choice X 1) (u : D.what₂.Word) :
    {y : D.what₂.Tau → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS | ∀ τ, Matrix.of (y τ) ∈
      Formalism.QuantumDeterminants.UWset D.R.k D.R.rS (zB X (C.Qi τ) u τ)} ⊆ Set.range (trI C) := by sorry
