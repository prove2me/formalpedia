-- Prove2me | Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ChainOnto_levRes_step
-- name    : GlobalTheory.ChainOnto.levRes_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:06:21.644999+00:00
-- url     : https://prove2.me/theorems/f1a78690-506b-5ae6-8a6c-03bda4403a49
-- title:
--   Chain Onto: lev Res step
-- statement:
--   The Chain Onto construction uses the lev Res step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftChainSplittingCharactersResidueUnramifi.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftChainSplittingCharactersResidueUnramifi.lean#L22-L44

import Mathlib
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnrOffOne
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleCharRestrictLocalUnitsResidueCharStatement
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifiStatement
import Definitions.hex_bd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharTameAtOfFactorsThroughResidueStatement
import Definitions.hex_cb.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharacterEquivalenceLocalData
import Definitions.hex_ef.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTuple
import Definitions.hex_a4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HatCPhiHat
import Definitions.hex_08.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainSplittingCharactersResidueUnramifi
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
open GlobalTheory GlobalTheory.ChainOnto
open GlobalTheory.StepLaw
open Classical

theorem GlobalTheory.ChainOnto.levRes_step : ∀ (D : D7) (c : Com D), c.Is → ∀ k < D.R.m, (∀ PP ∈ c.Pg, GlobalTheory.StepLaw.ResAt (c.chS (k + 1)) PP (c.chi (k + 1) PP)⁻¹ ∧ GlobalTheory.StepLaw.ResAt (c.chT (k + 1)) PP (c.chi (k + 1) PP)⁻¹) ∧ GlobalTheory.StepLaw.UnrOff (c.chS (k + 1)) c.Pg ∧ GlobalTheory.StepLaw.UnrOff (c.chT (k + 1)) c.Pg := by sorry
