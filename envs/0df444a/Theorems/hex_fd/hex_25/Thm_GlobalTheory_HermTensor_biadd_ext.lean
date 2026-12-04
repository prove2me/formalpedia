-- Prove2me | Theorems.hex_fd.hex_25.Thm_GlobalTheory_HermTensor_biadd_ext
-- name    : GlobalTheory.HermTensor.biadd_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:56:01.821321+00:00
-- url     : https://prove2.me/theorems/fd2519db-9056-5fa3-918c-59cd4d77305a
-- title:
--   Herm Tensor: biadd ext
-- statement:
--   The Herm Tensor construction uses the biadd ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ThetaCubIsPullCubical.lean#L273-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ThetaCubIsPullCubical.lean#L273-L287

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HermTensor
variable {S : Scheme.{0}} {G A T T' : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
variable {O : Type} [CommRing O] [StarRing O] {M : Type} [AddCommGroup M] [Module O M]
  {a : OAct O G} {b : OAct O A} (t : IsTensor A b G a M) (P : Summand O M) (h : HermForm O M)
variable {L : LB G.left} (hL : L.IsLB) (hΘ : ∃ s : LB.Gen (Theta G L), s.IsGen) (hadj : IsAdj a L)
omit [StarRing O]
include t

theorem GlobalTheory.HermTensor.biadd_ext {V : Type 1} [AddCommGroup V] (β κ : (T ⟶ A) → (T ⟶ A) → V)
    (β₁ : ∀ x y z, β (x * y) z = β x z + β y z) (β₂ : ∀ x y z, β x (y * z) = β x y + β x z)
    (κ₁ : ∀ x y z, κ (x * y) z = κ x z + κ y z) (κ₂ : ∀ x y z, κ x (y * z) = κ x y + κ x z)
    (e : ∀ m n (x z : T ⟶ G), β (x ≫ t.tmul m) (z ≫ t.tmul n) = κ (x ≫ t.tmul m) (z ≫ t.tmul n)) (x z : T ⟶ A) :
    β x z = κ x z := by sorry
