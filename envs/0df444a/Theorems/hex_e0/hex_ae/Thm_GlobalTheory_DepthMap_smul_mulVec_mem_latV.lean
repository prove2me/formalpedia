-- Prove2me | Theorems.hex_e0.hex_ae.Thm_GlobalTheory_DepthMap_smul_mulVec_mem_latV
-- name    : GlobalTheory.DepthMap.smul_mulVec_mem_latV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:28:39.531039+00:00
-- url     : https://prove2.me/theorems/e0ae2912-2e5e-55df-b808-691c4e561c15
-- title:
--   Depth Map: smul mul Vec mem lat V
-- statement:
--   The Depth Map construction uses the smul mul Vec mem lat V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeScalingAtS0.lean#L163-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeScalingAtS0.lean#L163-L242

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MxAtOfMemDepLat
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_1c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlace
import Definitions.hex_64.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralAdeleSmulDepthLatticeGridRowMemLatO
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedGridArrowLatticeIffIntegralFrameMatr
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsValuationOneElementAtGridPlaces
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_df.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeScalingAtS0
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.CharXFB
noncomputable section
set_option maxHeartbeats 800000
open GlobalTheory.DepthMap

theorem GlobalTheory.DepthMap.smul_mulVec_mem_latV : All fun {D} _ _ {sc} {G} _ _ => ∀ i, i < D.R.m → ∀ u ∈ latRow G i, ∀ v ∈ G.pl.S0, ∀ y ∈ latV (G.V (.grid (i + 1) 0)) (G.Λ (.grid (i + 1) 0)) (· = v), ∀ s ∈ GlobalTheory.SeeSaw.idV (D.host.AA⁻¹ * ((G.pl.modul sc : Ideal (𝓞 D.host.E)) : GlobalTheory.SeeSaw.FI D)⁻¹) v, s • (u *ᵥ y) ∈ latV (G.V (.grid i 0)) (G.Λ (.grid i 0)) (· = v) := by sorry
