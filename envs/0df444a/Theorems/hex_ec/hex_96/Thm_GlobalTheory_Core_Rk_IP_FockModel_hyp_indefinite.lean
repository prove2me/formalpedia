-- Prove2me | Theorems.hex_ec.hex_96.Thm_GlobalTheory_Core_Rk_IP_FockModel_hyp_indefinite
-- name    : GlobalTheory.Core.Rk.IP.FockModel.hyp_indefinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:36.196661+00:00
-- url     : https://prove2.me/theorems/ec961ab0-567f-5ce5-b686-63bbca72cf15
-- title:
--   Fock Model: hyp indefinite
-- statement:
--   The Fock Model construction uses the hyp indefinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ConclusionZero.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ConclusionZero.lean#L72-L81

import Mathlib
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SiegelWeilFock
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorFiniteUnderCompactCommutingCartan
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCartanInvolutionCommuteMaximalCompact
import Definitions.hex_84.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSeesawTensorMapPolynomialFockVector
import Definitions.hex_e2.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramAtP
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ConclusionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.IP.FockModel
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Core.Rk.IP.FockModel.hyp_indefinite (D : D7) : ∃ A B : HSp D, 1 ≤ A.rank ∧ A.rank < B.rank ∧ B.rank ≤ 2 * A.rank ∧
    A.rank + wittIndex B < B.rank ∧ (∀ τ, B.sig τ = (8, 1)) ∧ HSpace.SigOK B ∧ Hyp A B := by sorry
