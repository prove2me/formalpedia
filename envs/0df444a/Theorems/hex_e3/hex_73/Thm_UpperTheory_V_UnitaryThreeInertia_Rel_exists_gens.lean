-- Prove2me | Theorems.hex_e3.hex_73.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_exists_gens
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.exists_gens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:32:45.854049+00:00
-- url     : https://prove2.me/theorems/e3739fdf-c605-4454-8c20-ecc1da52cca4
-- title:
--   Rel: exists gens
-- statement:
--   The Rel construction uses the exists gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L300-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L300-L309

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
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]

theorem UpperTheory.V.UnitaryThreeInertia.Rel.exists_gens [Finite A] [Finite (ResidueField O)] {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (n : ℤ → ℕ)
    (hc : ∀ j, Nat.card (J.map (Ideal.Quotient.mk (Kj 𝒜 J j))) ≤ Nat.card (ResidueField O) ^ n j) :
    ∃ f : (j : ℤ) → Fin (n j) → A, (∀ j i, f j i ∈ J ∧ f j i ∈ 𝒜 j) ∧
      J ≤ Ideal.span (⋃ j, Set.range (f j)) ⊔ maximalIdeal A * J := by sorry
