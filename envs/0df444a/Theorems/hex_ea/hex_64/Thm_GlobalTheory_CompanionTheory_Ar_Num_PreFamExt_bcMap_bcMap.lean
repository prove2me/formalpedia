-- Prove2me | Theorems.hex_ea.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bcMap_bcMap
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.bcMap_bcMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:12:33.041123+00:00
-- url     : https://prove2.me/theorems/ea64e19f-cb10-4260-85c8-8d6c4a677e88
-- title:
--   Pre Fam Ext: bc Map bc Map
-- statement:
--   The Pre Fam Ext construction uses the bc Map bc Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L78-L80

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
variable {O O' Ω Ω' C : Type} [CommRing O] [CommRing O'] [Field Ω] [Field Ω'] [Field C] [Algebra O O']
  [Algebra O Ω] [Algebra Ω Ω'] [Algebra O Ω'] [Algebra O' Ω'] [Algebra O C] [Algebra O' C] [Algebra Ω C]
  [Algebra Ω' C] [IsScalarTower O O' C] [IsScalarTower Ω Ω' C]
  {F : Type} [Zero F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
omit [Algebra O' C] [Algebra O C]
variable (Ω' C)

theorem GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.bcMap_bcMap (ι : Type) (v : ι → Ω) : bcMap Ω' C ι (bcMap Ω Ω' ι v) = bcMap Ω C ι v := by sorry
