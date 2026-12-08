-- Prove2me | Theorems.hex_fe.hex_81.Thm_GlobalTheory_LatBridge_sub_mem_hatL
-- name    : GlobalTheory.LatBridge.sub_mem_hatL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T06:07:32.161478+00:00
-- url     : https://prove2.me/theorems/fe81b326-f2d3-50b9-8ab7-f80740967962
-- title:
--   Lat Bridge: sub mem hat L
-- statement:
--   The Lat Bridge construction uses the sub mem hat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubMemLatticeCompletionOfSupportedPlaces.lean#L62-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubMemLatticeCompletionOfSupportedPlaces.lean#L62-L96

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_80.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralBasisCompletion
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_17.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLatticeCompletionAtPlacesOfFinPartMemHatLatti
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOffStatement
import Definitions.hex_1c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeCompletionAtPlacesMemCompletedHermitianLa
import Definitions.hex_9a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubMemLatticeCompletionOfSupportedPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
open GlobalTheory GlobalTheory.LatBridge
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

theorem GlobalTheory.LatBridge.sub_mem_hatL : ∀ (D : D7) (S : HSp D) (P : GlobalTheory.FinPl.Pl D → Prop) (L L' : GlobalTheory.FinPl.Lat S) (g : GA D S), g ∈ grpAt S P →
  (∀ y : Fin S.rank → AE D, y ∈ latV S L P → (mt S g - 1) *ᵥ y ∈ latV S L' P) →
  ∀ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) L, (Lev.finE S g).1 *ᵥ x - x ∈ Formalism.L2.Herm.hatL (F := D.host.F) L' := by sorry
