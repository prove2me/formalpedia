-- Prove2me | Theorems.hex_e0.hex_ec.Thm_GlobalTheory_CovGrp_trI_mul
-- name    : GlobalTheory.CovGrp.trI_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:27:51.955288+00:00
-- url     : https://prove2.me/theorems/e0ec60a8-83a0-5acf-9886-ae06ee206010
-- title:
--   Cov Grp: tr I mul
-- statement:
--   The Cov Grp construction uses the tr I mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealIntegralUnipotentBesselModelsCountableSubgro.lean#L119-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealIntegralUnipotentBesselModelsCountableSubgro.lean#L119-L134

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealIntegralUnipotentBesselModelsCountableSubgro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovGrp
open Formalism.QuantumDeterminants Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.TypeAsm

theorem GlobalTheory.CovGrp.trI_mul {D : D7} {X : HidaSetting D} (C : Choice X 1) (s t : X.B.I.Ginf) :
    trI C (s * t) = GlobalTheory.DegVol.mulP (trI C s) (trI C t) := by sorry
