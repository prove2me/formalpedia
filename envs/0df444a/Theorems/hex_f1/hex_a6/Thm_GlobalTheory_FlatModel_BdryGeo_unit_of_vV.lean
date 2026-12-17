-- Prove2me | Theorems.hex_f1.hex_a6.Thm_GlobalTheory_FlatModel_BdryGeo_unit_of_vV
-- name    : GlobalTheory.FlatModel.BdryGeo.unit_of_vV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:59:38.663662+00:00
-- url     : https://prove2.me/theorems/f1a6a2e4-0031-5c8a-bd45-9458ef2de4c7
-- title:
--   Bdry Geo: unit of v V
-- statement:
--   The Bdry Geo construction uses the unit of v V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelMapFlatExtension.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelMapFlatExtension.lean#L24-L43

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionIntegralFrameStatement
import Definitions.hex_c9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrOverHeightOneStatement
import Definitions.hex_21.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseRingUnitsInvertPStatement
import Definitions.hex_e5.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibrePointFieldStatement
import Definitions.hex_ea.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelDomainOverInclusionStatement
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelConjugateEmbeddingStatement
import Definitions.hex_51.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapFlatExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.BdryGeo

theorem GlobalTheory.FlatModel.BdryGeo.unit_of_vV (T : CDVR) {x : T.Fr} (hx : x ≠ 0) (h0 : vV T.V x = 0) :
    ∃ u : T.Vˣ, algebraMap T.V T.Fr (u : T.V) = x := by sorry
