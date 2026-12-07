-- Prove2me | Theorems.hex_e6.hex_21.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_rW_row
-- name    : GlobalTheory.CompanionTheory.SphTheta.InertRw.rW_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:13.375678+00:00
-- url     : https://prove2.me/theorems/e6210ab8-1cd2-5518-bd24-5ddff2897635
-- title:
--   Inert Rw: r W row
-- statement:
--   The Inert Rw construction uses the r W row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralSubst.lean#L142-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralSubst.lean#L142-L226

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
variable (μ : Measure E) [μ.IsAddHaarMeasure] (χ : AddChar F Circle) (σ : E ≃ₐ[F] E)

theorem GlobalTheory.CompanionTheory.SphTheta.InertRw.rW_row (hm : ∀ x y : F, x ≠ 0 → y ≠ 0 → nsg E (x * y) = nsg E x * nsg E y)
    (hs : ∀ x : F, x ≠ 0 → nsg E x * nsg E x = 1) (hn1 : nsg E (-1 : F) = 1)
    (hint : ∀ (δ : F) (y : E),
      (δ ∈ 𝒪[F] → ∫ u : E, (χ (δ * Algebra.norm F u - Algebra.trace F E (y * u)) : ℂ) * intInd u ∂μ
        = intInd y) ∧
      (δ ∉ 𝒪[F] → ∫ u : E, (χ (δ * Algebra.norm F u - Algebra.trace F E (y * u)) : ℂ) * intInd u ∂μ
        = nsg E δ * (((modulus δ : ℝ)⁻¹ : ℝ) : ℂ) * (χ (-(Algebra.norm F y) / δ) : ℂ)
          * intInd (y * algebraMap F E δ⁻¹)))
    (g : GL (Fin 2) F) (t : Eˣ) (hdet : Algebra.norm F (t : E) = (g.val).det) :
    rW χ σ μ 1 (g.val 0 0 / (g.val).det) (g.val 0 1) (g.val 1 0 / (g.val).det) (g.val 1 1)
        (fun x => intInd (x * (t : E))) 1
      = (((modulus (mRow g) : ℝ)⁻¹ : ℝ) : ℂ) * nsg E (mRow g) * (χ (xRow g) : ℂ)
        * intInd ((t : E) * algebraMap F E (mRow g)⁻¹) := by sorry
