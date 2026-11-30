-- Prove2me | Theorems.hex_fb.hex_c6.Thm_GroundTheory_Arith_Abelian_dvd_partials_of_singular
-- name    : GroundTheory.Arith.Abelian.dvd_partials_of_singular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:24:25.936155+00:00
-- url     : https://prove2.me/theorems/fbc63f84-90c4-50ab-a0a4-41a970ca03af
-- title:
--   Abelian: dvd partials of singular
-- statement:
--   The Abelian construction uses the dvd partials of singular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L167-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L167-L176

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
omit [IsFractionRing 𝒪 K]

theorem GroundTheory.Arith.Abelian.dvd_partials_of_singular {x y : 𝒪} (h : W.toAffine.Equation x y)
    (hs : ¬(curveRed W).Nonsingular (residue 𝒪 x) (residue 𝒪 y)) :
    π ∣ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ∧ π ∣ 2 * y + W.a₁ * x + W.a₃ := by sorry
