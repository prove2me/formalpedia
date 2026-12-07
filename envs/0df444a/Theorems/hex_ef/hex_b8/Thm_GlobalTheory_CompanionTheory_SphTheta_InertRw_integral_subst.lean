-- Prove2me | Theorems.hex_ef.hex_b8.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_integral_subst
-- name    : GlobalTheory.CompanionTheory.SphTheta.InertRw.integral_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:42.348493+00:00
-- url     : https://prove2.me/theorems/efb81817-68c4-52eb-9e37-4856ad86b1a5
-- title:
--   Inert Rw: integral subst
-- statement:
--   The Inert Rw construction uses the integral subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralSubst.lean#L51-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralSubst.lean#L51-L86

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertRw
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open Ad3.K.GL2LocalData (nsg rW)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
variable [MeasurableSpace E] [BorelSpace E]

theorem GlobalTheory.CompanionTheory.SphTheta.InertRw.integral_subst (μ : Measure E) [μ.IsAddHaarMeasure] (χ : AddChar F Circle)
    (σ : E ≃ₐ[F] E) (a c d : F) (hc : c ≠ 0) (t : Eˣ) :
    ∫ u : E, (χ ((a / Algebra.norm F (t : E) * Algebra.norm F (1 : E) + d * Algebra.norm F u
        - Algebra.trace F E (σ 1 * u)) / (c / Algebra.norm F (t : E))) : ℂ) * intInd (u * (t : E)) ∂μ
      = (((modulus (t : E) : ℝ)⁻¹ : ℝ) : ℂ) * ((χ (a / c) : ℂ) *
        ∫ u : E, (χ (d / c * Algebra.norm F u
          - Algebra.trace F E (conj F E (t : E) * algebraMap F E c⁻¹ * u)) : ℂ) * intInd u ∂μ) := by sorry
