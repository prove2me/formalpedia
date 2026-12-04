-- Prove2me | Theorems.hex_df.hex_f4.Thm_GlobalTheory_PerQ_Co_PtInt_natW_sgT
-- name    : GlobalTheory.PerQ.Co.PtInt.natW_sgT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:02:00.299855+00:00
-- url     : https://prove2.me/theorems/dff4b96b-a727-5e8a-8d6e-cc3af6529594
-- title:
--   Pt Int: nat W sg T
-- statement:
--   The Pt Int construction uses the nat W sg T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralHyperplaneFormOfLocalCoordsIntegra.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralHyperplaneFormOfLocalCoordsIntegra.lean#L12-L19

import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalBasisRepLatticeIntegralCoordsSpecStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHermitianFormDescentCoefficientFieldStatement
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWHlatIffStatement
import Definitions.hex_92.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWDelAtrIffStatement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralHyperplaneFormOfLocalCoordsIntegra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Co GlobalTheory.PerQ.Co.PtInt

theorem GlobalTheory.PerQ.Co.PtInt.natW_sgT {B : Base} {X : PreX B.toPre} (I : TC B X) (u : B.Word) (a : I.ι) (τ : B.fields.Tau) :
    ((I.perIn u a).sgT τ).natW = ((I.perIn u a).sg τ).natW := by sorry
