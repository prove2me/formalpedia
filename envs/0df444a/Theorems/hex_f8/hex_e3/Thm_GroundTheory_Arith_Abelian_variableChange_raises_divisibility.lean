-- Prove2me | Theorems.hex_f8.hex_e3.Thm_GroundTheory_Arith_Abelian_variableChange_raises_divisibility
-- name    : GroundTheory.Arith.Abelian.variableChange_raises_divisibility
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:16.159745+00:00
-- url     : https://prove2.me/theorems/f8e3d648-6b66-5ffb-ad5e-08f79ef97931
-- title:
--   Abelian: variable Change raises divisibility
-- statement:
--   The Abelian construction uses the variable Change raises divisibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L35-L48

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.variableChange_raises_divisibility {A₁ A₂ A₃ A₄ A₆ : 𝒪} (h1 : W.a₁ = π * A₁) (h2 : W.a₂ = π * A₂)
    (h3 : W.a₃ = π ^ 2 * A₃) (h4 : W.a₄ = π ^ 2 * A₄) (h6 : W.a₆ = π ^ 3 * A₆) {X₁ : 𝒪}
    (hP : π ∣ X₁ ^ 3 + A₂ * X₁ ^ 2 + A₄ * X₁ + A₆) (hD : π ∣ 3 * X₁ ^ 2 + 2 * A₂ * X₁ + A₄) :
    let W' := (⟨1, π * X₁, 0, 0⟩ : VariableChange 𝒪) • W
    π ∣ W'.a₁ ∧ π ∣ W'.a₂ ∧ π ^ 2 ∣ W'.a₃ ∧ π ^ 3 ∣ W'.a₄ ∧ π ^ 4 ∣ W'.a₆ := by sorry
