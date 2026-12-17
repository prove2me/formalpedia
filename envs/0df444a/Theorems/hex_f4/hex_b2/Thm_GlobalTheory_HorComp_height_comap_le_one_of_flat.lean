-- Prove2me | Theorems.hex_f4.hex_b2.Thm_GlobalTheory_HorComp_height_comap_le_one_of_flat
-- name    : GlobalTheory.HorComp.height_comap_le_one_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:08.003599+00:00
-- url     : https://prove2.me/theorems/f4b2252e-efc1-5389-8670-05c31af22b50
-- title:
--   Hor Comp: height comap le one of flat
-- statement:
--   The Hor Comp construction uses the height comap le one of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIrreducibleAbelianLocusComponent.lean#L28-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIrreducibleAbelianLocusComponent.lean#L28-L72

import Mathlib
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapCompSpMap
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionGenericComplexFibre
import Definitions.hex_08.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightEqOfMemMinimalPrimesMap
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_d2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIrreducibleAbelianLocusComponent
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open GlobalTheory.HorComp
set_option autoImplicit false
open GlobalTheory GlobalTheory.HorComp
open TensorProduct ReciprocityTheory.CA
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem GlobalTheory.HorComp.height_comap_le_one_of_flat (O K A : Type) [CommRing O] [IsNoetherianRing O] [Field K] [Algebra O K]
    [Module.Flat O K] [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A]
    (P Q : Ideal (K ⊗[O] A)) (f : K ⊗[O] A) (hP : P ∈ minimalPrimes (K ⊗[O] A))
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    (Q.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] K ⊗[O] A)).height ≤ 1 := by sorry
