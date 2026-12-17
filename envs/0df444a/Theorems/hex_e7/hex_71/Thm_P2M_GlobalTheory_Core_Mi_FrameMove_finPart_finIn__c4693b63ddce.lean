-- Prove2me | Theorems.hex_e7.hex_71.Thm_P2M_GlobalTheory_Core_Mi_FrameMove_finPart_finIn__c4693b63ddce
-- name    : P2M_GlobalTheory_Core_Mi_FrameMove_finPart_finIn__c4693b63ddce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:16.037907+00:00
-- url     : https://prove2.me/theorems/e7712a2e-41eb-5369-8418-01ca0862b4b8
-- title:
--   P2 M Global Theory Core Mi Frame Move fin Part fin In  c4693b63ddce: P2 M Global Theory Core Mi Frame Move fin Part fin In  c4693b63ddce
-- statement:
--   The P2 M Global Theory Core Mi Frame Move fin Part fin In  c4693b63ddce construction uses the P2 M Global Theory Core Mi Frame Move fin Part fin In  c4693b63ddce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFrameFinitePartMulOfCarriesLattice.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFrameFinitePartMulOfCarriesLattice.lean#L22-L31

import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_1c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeCompletionAtPlacesMemCompletedHermitianLa
import Definitions.hex_17.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLatticeCompletionAtPlacesOfFinPartMemHatLatti
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_03.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFrameFinitePartMulOfCarriesLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.FrameMove
variable {D : D7}

theorem P2M_GlobalTheory_Core_Mi_FrameMove_finPart_finIn__c4693b63ddce (z : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) :
    finPart D (GlobalTheory.FinPlLoc.finIn D z) = z := by sorry

alias «GlobalTheory».«Core».«Mi».«FrameMove».«finPart_finIn'» := P2M_GlobalTheory_Core_Mi_FrameMove_finPart_finIn__c4693b63ddce
