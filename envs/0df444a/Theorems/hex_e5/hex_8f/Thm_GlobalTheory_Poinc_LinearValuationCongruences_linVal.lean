-- Prove2me | Theorems.hex_e5.hex_8f.Thm_GlobalTheory_Poinc_LinearValuationCongruences_linVal
-- name    : GlobalTheory.Poinc.LinearValuationCongruences.linVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:49:50.711149+00:00
-- url     : https://prove2.me/theorems/e58fca38-5926-53f5-a47f-79a959a1f215
-- title:
--   Linear Valuation Congruences: lin Val
-- statement:
--   The Linear Valuation Congruences construction uses the lin Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongModOfSpan.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongModOfSpan.lean#L33-L55

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_bf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedFormStatement
import Definitions.hex_80.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruentTupleUnimodularImageOrLargeStatement
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingTermUniqueSupportedBalancedConeStatement
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonalStatement
import Definitions.hex_cd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongModOfSpan
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.LinearValuationCongruences

theorem GlobalTheory.Poinc.LinearValuationCongruences.linVal {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {d : ℕ} {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] {r m : ℕ} {γ : Fin r → LinearMap.BilinForm ℤ X} {a : Fin m → X} (hγ : φ.LinearOn γ)
    (hs : Supports bar φ d γ a) {β : LinearMap.BilinForm ℤ X} {k : ℕ} {c : Fin r → ℕ} (hk : 0 < k)
    (hβ : k • β = ∑ j, c j • γ j) : (d : ℝ) * φ.evalZ β = ((∑ i, β (a i) (a i) : ℤ) : ℝ) := by sorry
