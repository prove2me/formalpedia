-- Prove2me | Theorems.hex_f7.hex_3c.Thm_P2M_GlobalTheory_RealDict_LineStab_thO_zero__46bdccbe24ba
-- name    : P2M_GlobalTheory_RealDict_LineStab_thO_zero__46bdccbe24ba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:15:47.691758+00:00
-- url     : https://prove2.me/theorems/f73cce04-c981-5952-a061-747395c0c4a9
-- title:
--   P2 M Global Theory Real Dict Line Stab th O zero  46bdccbe24ba: P2 M Global Theory Real Dict Line Stab th O zero  46bdccbe24ba
-- statement:
--   The P2 M Global Theory Real Dict Line Stab th O zero  46bdccbe24ba construction uses the P2 M Global Theory Real Dict Line Stab th O zero  46bdccbe24ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilModelFiniteExponent.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilModelFiniteExponent.lean#L33-L40

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_63.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPairReading
import Definitions.hex_fe.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SkewSpaceLineOneParamFockDerivativeStatement
import Definitions.hex_ba.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealDictionaryPrintHypothesesStatement
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThOInjective
import Definitions.hex_6f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionTransfer
import Definitions.hex_84.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfTensEq
import Definitions.hex_9e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelFiniteExponent
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.RealDict GlobalTheory.RealDict.LineStab

theorem P2M_GlobalTheory_RealDict_LineStab_thO_zero__46bdccbe24ba {m k d : ℕ} {D : D7} {Y : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc D.host.F D.host.E m}
    {Z : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc D.host.F D.host.E k} (Mo : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Model D.sp.cm.sig Y Z)
    (ψ : AddChar (AF D.host.F) ℂ) (G : Matrix (Fin m) (Fin m) D.host.E) (e : Fin k ≃ Fin d) :
    GlobalTheory.TripleRead.thO Mo ψ G e 0 = 0 := by sorry

alias «GlobalTheory».«RealDict».«LineStab».«thO_zero'» := P2M_GlobalTheory_RealDict_LineStab_thO_zero__46bdccbe24ba
