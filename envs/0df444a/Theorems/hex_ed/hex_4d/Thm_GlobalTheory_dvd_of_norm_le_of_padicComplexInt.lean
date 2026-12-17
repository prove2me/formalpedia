-- Prove2me | Theorems.hex_ed.hex_4d.Thm_GlobalTheory_dvd_of_norm_le_of_padicComplexInt
-- name    : GlobalTheory.dvd_of_norm_le_of_padicComplexInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:08.522278+00:00
-- url     : https://prove2.me/theorems/ed4d4463-3504-5dce-aa62-53fd09575a2e
-- title:
--   Global Theory: dvd of norm le of padic Complex Int
-- statement:
--   The Global Theory construction uses the dvd of norm le of padic Complex Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ElementOfDvrTestPoints.lean#L23-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ElementOfDvrTestPoints.lean#L23-L96

import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_35.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStatementHolds
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsIntegralCoeffZeroMulOfAevalInv
import Definitions.hex_90.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ElementOfDvrTestPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory

theorem GlobalTheory.dvd_of_norm_le_of_padicComplexInt (p : ℕ) [Fact p.Prime] (V' : Type) [CommRing V'] [IsDomain V']
    [IsDiscreteValuationRing V'] (kO : V' →+* 𝓞_ℂ_[p]) (hkO : Function.Injective kO)
    (hpT : (p : V') ∈ IsLocalRing.maximalIdeal V') (a b : V') (hb : b ≠ 0)
    (hle : ‖algebraMap 𝓞_ℂ_[p] ℂ_[p] (kO a)‖ ≤ ‖algebraMap 𝓞_ℂ_[p] ℂ_[p] (kO b)‖) : b ∣ a := by sorry
