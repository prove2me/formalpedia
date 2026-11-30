-- Prove2me | Theorems.hex_ee.hex_82.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_recursion
-- name    : GroundTheory.Automorphic.Spherical.zonalSpherical_recursion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:50.528161+00:00
-- url     : https://prove2.me/theorems/ee82e747-8b29-5ea4-ab28-1e06338d659a
-- title:
--   Spherical: zonal Spherical recursion
-- statement:
--   The Spherical construction uses the zonal Spherical recursion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L176-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L176-L188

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

theorem GroundTheory.Automorphic.Spherical.zonalSpherical_recursion (z : Fin n → ℂˣ) {l : Fin n → ℤ} (hl : Antitone l) {r : ℕ}
    (hr : r ≤ n) :
    sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) * zonalSpherical μ z (torusPow F n l) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (kappa F S : ℂ) * zonalSpherical μ z (torusPow F n (l + lamS S)) := by sorry
