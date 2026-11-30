-- Prove2me | Theorems.hex_dc.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bcMap_smul__1cff4eb1dd7b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bcMap_smul__1cff4eb1dd7b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:06.157584+00:00
-- url     : https://prove2.me/theorems/dc005be2-7ab9-5a90-8365-3a2050bedaf0
-- title:
--   P2 M Global Theory Companion Theory Ar Num Pre Fam Ext bc Map smul  1cff4eb1dd7b: P2 M Global Theory Companion Theory Ar Num Pre Fam Ext bc Map smul  1cff4eb1dd7b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Num Pre Fam Ext bc Map smul  1cff4eb1dd7b construction uses the P2 M Global Theory Companion Theory Ar Num Pre Fam Ext bc Map smul  1cff4eb1dd7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L112-L115

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC

theorem P2M_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bcMap_smul__1cff4eb1dd7b {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω'] {ι : Type} (a : Ω) (v : ι → Ω) :
    bcMap Ω Ω' ι (a • v) = algebraMap Ω Ω' a • bcMap Ω Ω' ι v := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Num».«PreFamExt».«bcMap_smul'» := P2M_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bcMap_smul__1cff4eb1dd7b
