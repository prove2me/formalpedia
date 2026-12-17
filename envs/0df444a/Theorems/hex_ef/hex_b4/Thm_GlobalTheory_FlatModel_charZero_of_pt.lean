-- Prove2me | Theorems.hex_ef.hex_b4.Thm_GlobalTheory_FlatModel_charZero_of_pt
-- name    : GlobalTheory.FlatModel.charZero_of_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:26:17.860883+00:00
-- url     : https://prove2.me/theorems/efb43ccd-d63e-5d8b-b457-9327976d2d50
-- title:
--   Flat Model: char Zero of pt
-- statement:
--   The Flat Model construction uses the char Zero of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateLocalOfKernelAtPoint.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateLocalOfKernelAtPoint.lean#L25-L29

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTangentPresentationPrime
import Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsOfGenericLevelStatement
import Definitions.hex_7c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLocallyNoetherianStatement
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointLiftToFieldStatement
import Definitions.hex_22.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedPointExtensionStatement
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisFrameMapStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLocalOfKernelAtPoint
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
open GlobalTheory.FlatModel
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.charZero_of_pt {R : Type} [CommRing R] [IsDomain R] (F : IntermediateField ℚ ℂ)
    (f : Sp (FractionRing R) ⟶ Sp F) : CharZero R := by sorry
