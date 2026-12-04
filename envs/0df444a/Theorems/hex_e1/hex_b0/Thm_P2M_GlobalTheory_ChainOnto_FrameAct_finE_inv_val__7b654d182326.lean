-- Prove2me | Theorems.hex_e1.hex_b0.Thm_P2M_GlobalTheory_ChainOnto_FrameAct_finE_inv_val__7b654d182326
-- name    : P2M_GlobalTheory_ChainOnto_FrameAct_finE_inv_val__7b654d182326
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:47:21.025374+00:00
-- url     : https://prove2.me/theorems/e1b0bfbf-223d-5733-996e-dcba6390ad29
-- title:
--   P2 M Global Theory Chain Onto Frame Act fin E inv val  7b654d182326: P2 M Global Theory Chain Onto Frame Act fin E inv val  7b654d182326
-- statement:
--   The P2 M Global Theory Chain Onto Frame Act fin E inv val  7b654d182326 construction uses the P2 M Global Theory Chain Onto Frame Act fin E inv val  7b654d182326 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameMatrixWeilPairActionLeftInv.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameMatrixWeilPairActionLeftInv.lean#L14-L16

import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_65.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameMatrixWeilPairActionLeftInv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.FrameAct

theorem P2M_GlobalTheory_ChainOnto_FrameAct_finE_inv_val__7b654d182326 {D : D7} (V : HSp D) (g : GA D V) :
    ((Lev.finE V g)⁻¹).1 = (Formalism.L2.Theta.mt V g⁻¹).map (toEAf D) := by sorry

alias «GlobalTheory».«ChainOnto».«FrameAct».«finE_inv_val'» := P2M_GlobalTheory_ChainOnto_FrameAct_finE_inv_val__7b654d182326
