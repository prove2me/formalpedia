-- Prove2me | Theorems.hex_f4.hex_1d.Thm_GroundTheory_Automorphic_GodementJacquet_integral_shell_integralIndicator
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_shell_integralIndicator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:20:45.705996+00:00
-- url     : https://prove2.me/theorems/f41d6f5e-cf16-59a7-b4c2-abc39f7939d4
-- title:
--   Godement Jacquet: integral shell integral Indicator
-- statement:
--   The Godement Jacquet construction uses the integral shell integral Indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L147-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L147-L169

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}

theorem GroundTheory.Automorphic.GodementJacquet.integral_shell_integralIndicator (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    (f : GL (Fin n) F → ℂ) (s : ℂ) (m : ℕ) :
    ∫ g in {g : GL (Fin n) F | ordDet g = (m : ℤ)},
        integralIndicator F n (g : Matrix (Fin n) (Fin n) F) * f g * detPow g s ∂μ =
      qs F s ^ m * ∫ g, (integralHecke μ m : HeckeAlgebra μ) g * f g ∂μ := by sorry
