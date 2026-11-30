-- Prove2me | Theorems.hex_ed.hex_1f.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_nonempty_gradedAlgebra_map
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.nonempty_gradedAlgebra_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:22:32.690016+00:00
-- url     : https://prove2.me/theorems/ed1fdf23-8191-42e0-8f2b-84702d935a7d
-- title:
--   Rel: nonempty graded Algebra map
-- statement:
--   The Rel construction uses the nonempty graded Algebra map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L131-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L131-L152

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel

theorem UpperTheory.V.UnitaryThreeInertia.Rel.nonempty_gradedAlgebra_map {O A B : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
    (𝒜 : ℤ → Submodule O A) [SetLike.GradedMonoid 𝒜] (e : ℤ → A →ₗ[O] A)
    (h1 : ∀ j, ∀ x ∈ 𝒜 j, e j x = x) (h2 : ∀ i j, i ≠ j → ∀ x ∈ 𝒜 i, e j x = 0) (φ : A →ₐ[O] B)
    (hk : ∀ j x, φ x = 0 → φ (e j x) = 0) (ht : ⨆ j, (𝒜 j).map φ.toLinearMap = ⊤) :
    Nonempty (GradedAlgebra fun j => (𝒜 j).map φ.toLinearMap) := by sorry
