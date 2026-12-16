-- Prove2me | Theorems.hex_f8.hex_ff.Thm_GlobalTheory_SiegelIntegral_exists_ptAt
-- name    : GlobalTheory.SiegelIntegral.exists_ptAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:45:55.299282+00:00
-- url     : https://prove2.me/theorems/f8ff1bb1-51e5-5fbd-8329-8351542ac598
-- title:
--   Siegel Integral: exists pt At
-- statement:
--   The Siegel Integral construction uses the exists pt At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelModuliIntegralNormalLocallyNoetherian.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelModuliIntegralNormalLocallyNoetherian.lean#L32-L34

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyStandardLevelPointsSameComponent
import Definitions.hex_d1.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_DenseGenericOfFlat
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrincipalSiegPreComplex
import Definitions.hex_b5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSchemeOfSmoothOverNormal
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TorusAlgebraicHolds
import Definitions.hex_b8.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NullstellensatzPointOfSystem
import Definitions.hex_57.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodTorusComplexPointSiegelFamilyStatement
import Definitions.hex_f3.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelModuliIntegralNormalLocallyNoetherian
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_bb.hex_7a.Thm_GlobalTheory_SiegelPtAt_exists_ptAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SiegelIntegral

theorem GlobalTheory.SiegelIntegral.exists_ptAt : ∀ (h k : ℕ) (K : Type) [Field K] (ζ : K) (σ : K →+* ℂ) (F : SFam h k ζ), 1 ≤ h → 3 ≤ k →
    Odd k → σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) → ∀ p : Sp ℂ ⟶ F.X, p ≫ F.s = spMap σ →
    ∃ τ : Matrix (Fin h) (Fin h) ℂ, KeyFam.PtAt F.univ p τ := by sorry
