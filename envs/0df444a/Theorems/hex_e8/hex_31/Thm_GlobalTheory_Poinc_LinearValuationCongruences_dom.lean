-- Prove2me | Theorems.hex_e8.hex_31.Thm_GlobalTheory_Poinc_LinearValuationCongruences_dom
-- name    : GlobalTheory.Poinc.LinearValuationCongruences.dom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:53:59.863147+00:00
-- url     : https://prove2.me/theorems/e831127e-7e2b-5987-98c2-091ec1ab44da
-- title:
--   Linear Valuation Congruences: dom
-- statement:
--   The Linear Valuation Congruences construction uses the dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongModOfSpan.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongModOfSpan.lean#L57-L73

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_bf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedFormStatement
import Definitions.hex_80.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruentTupleUnimodularImageOrLargeStatement
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingTermUniqueSupportedBalancedConeStatement
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonalStatement
import Definitions.hex_cd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongModOfSpan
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

theorem GlobalTheory.Poinc.LinearValuationCongruences.dom {K ι : Type} [NormedField K] [IsUltrametricDist K] (S : Finset ι) (g : ι → K) {a : ι} (ha : a ∈ S)
    (hlt : ∀ μ ∈ S, μ ≠ a → ‖g μ‖ < ‖g a‖) (z : K) (hz : ‖z - ∑ μ ∈ S, g μ‖ < ‖g a‖) : ‖z‖ = ‖g a‖ := by sorry
