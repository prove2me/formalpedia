-- Prove2me | Theorems.hex_ef.hex_44.Thm_P2M_GlobalTheory_AscFin_EndsPf_Chr_ratV_smul__d35278a78869
-- name    : P2M_GlobalTheory_AscFin_EndsPf_Chr_ratV_smul__d35278a78869
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:06.774811+00:00
-- url     : https://prove2.me/theorems/ef441f01-0ced-504a-ba74-0552282534cf
-- title:
--   P2 M Global Theory Asc Fin Ends Pf Chr rat V smul  d35278a78869: P2 M Global Theory Asc Fin Ends Pf Chr rat V smul  d35278a78869
-- statement:
--   The P2 M Global Theory Asc Fin Ends Pf Chr rat V smul  d35278a78869 construction uses the P2 M Global Theory Asc Fin Ends Pf Chr rat V smul  d35278a78869 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesFitGridEnds.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesFitGridEnds.lean#L23-L25

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesPerHaarScale
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEnds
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.EndsPf GlobalTheory.AscFin.EndsPf.Chr
open GlobalTheory.RowChain
variable {D : D7}

theorem P2M_GlobalTheory_AscFin_EndsPf_Chr_ratV_smul__d35278a78869 {n : ℕ} (a : D.host.E) (v : Fin n → D.host.E) : ratV (a • v) = incA D a • ratV v := by sorry

alias «GlobalTheory».«AscFin».«EndsPf».«Chr».«ratV_smul'» := P2M_GlobalTheory_AscFin_EndsPf_Chr_ratV_smul__d35278a78869
