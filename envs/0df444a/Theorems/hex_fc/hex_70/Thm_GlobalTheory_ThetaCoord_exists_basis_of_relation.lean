-- Prove2me | Theorems.hex_fc.hex_70.Thm_GlobalTheory_ThetaCoord_exists_basis_of_relation
-- name    : GlobalTheory.ThetaCoord.exists_basis_of_relation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:04:54.954732+00:00
-- url     : https://prove2.me/theorems/fc705c3d-7f63-5208-bc00-6b07fdb5e6c1
-- title:
--   Theta Coord: exists basis of relation
-- statement:
--   The Theta Coord construction uses the exists basis of relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L293-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L293-L312

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}

theorem GlobalTheory.ThetaCoord.exists_basis_of_relation {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {n M m : ℕ} [NeZero M]
    (hm : 0 < m) (u : (Fin n → ZMod M) → (Fin n → ZMod M) → Rˣ) (t : (Fin n → ZMod M) → V)
    (hr : ∀ a b, t a = (u a b : R) • t (a + m • b)) (hs : Submodule.span R (Set.range t) = ⊤)
    (hd : Module.finrank R V = m ^ n) :
    ∃ B : Module.Basis (Fin n → Fin m) R V, (∀ e, B e = t fun i => (e i : ℕ)) ∧
      ∀ a, t a = ((u (fun i => ((a i).val % m : ℕ)) (fun i => ((a i).val / m : ℕ)))⁻¹ : Rˣ) •
        B fun i => ⟨(a i).val % m, Nat.mod_lt _ hm⟩ := by sorry
