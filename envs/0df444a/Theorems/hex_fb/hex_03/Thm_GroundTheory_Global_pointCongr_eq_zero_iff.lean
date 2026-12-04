-- Prove2me | Theorems.hex_fb.hex_03.Thm_GroundTheory_Global_pointCongr_eq_zero_iff
-- name    : GroundTheory.Global.pointCongr_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:09:30.80999+00:00
-- url     : https://prove2.me/theorems/fb038e07-7b08-593c-8f0c-1aff13e0d093
-- title:
--   Global: point Congr eq zero iff
-- statement:
--   The Global construction uses the point Congr eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean#L83-L85

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable {F : Type*} [Field F] [DecidableEq F]

theorem GroundTheory.Global.pointCongr_eq_zero_iff {V₁ V₂ : WeierstrassCurve F} (h : V₁ = V₂)
    (P : V₁.toAffine.Point) : pointCongr h P = 0 ↔ P = 0 := by sorry
