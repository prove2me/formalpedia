-- Prove2me | Theorems.hex_e8.hex_7d.Thm_GroundTheory_Automorphic_Spherical_integral_mul_sphericalFun
-- name    : GroundTheory.Automorphic.Spherical.integral_mul_sphericalFun
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:52.825158+00:00
-- url     : https://prove2.me/theorems/e87dfb5f-7deb-57d6-80fc-543871ec27b5
-- title:
--   Spherical: integral mul spherical Fun
-- statement:
--   The Spherical construction uses the integral mul spherical Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L31-L48

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.integral_mul_sphericalFun (z : Fin n → ℂˣ) (h : SphericalHecke μ (F := F) (n := n))
    (y : GL (Fin n) F) :
    ∫ x, (h : HeckeAlgebra μ) x * sphericalFun (paramChar F z) (y * x) ∂μ =
      evalAt z (satakeTransform μ h) * sphericalFun (paramChar F z) y := by sorry
