-- Prove2me | Theorems.hex_f7.hex_da.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_fourier_kernel
-- name    : GroundTheory.Automorphic.GodementJacquet.integrable_fourier_kernel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:28.107161+00:00
-- url     : https://prove2.me/theorems/f7da1c00-cd3a-5a86-a1c8-3ac16acea997
-- title:
--   Godement Jacquet: integrable fourier kernel
-- statement:
--   The Godement Jacquet construction uses the integrable fourier kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L23-L36

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]

theorem GroundTheory.Automorphic.GodementJacquet.integrable_fourier_kernel {ψ : AddChar F Circle} (hψ : Continuous ψ)
    {Φ Ψ : Matrix (Fin m) (Fin m) F → ℂ} (hΦ : IsSchwartzBruhat Φ) (hΨ : IsSchwartzBruhat Ψ)
    (μ₁ : Measure F) [μ₁.IsAddHaarMeasure] (a b : Matrix (Fin m) (Fin m) F → Matrix (Fin m) (Fin m) F)
    (ha : Continuous a) (hb : Continuous b) (hbi : Integrable (fun X => Ψ (b X)) (matrixMeasure μ₁)) :
    Integrable (fun p : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F =>
      Φ p.1 * ((ψ (Matrix.trace (a p.1 * p.2)) : Circle) : ℂ) * Ψ (b p.2))
      ((matrixMeasure (n := Fin m) μ₁).prod (matrixMeasure μ₁)) := by sorry
