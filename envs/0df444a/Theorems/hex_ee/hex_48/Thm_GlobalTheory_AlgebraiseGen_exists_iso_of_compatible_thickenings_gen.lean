-- Prove2me | Theorems.hex_ee.hex_48.Thm_GlobalTheory_AlgebraiseGen_exists_iso_of_compatible_thickenings_gen
-- name    : GlobalTheory.AlgebraiseGen.exists_iso_of_compatible_thickenings_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:55:05.254003+00:00
-- url     : https://prove2.me/theorems/ee4863ef-1768-41c5-859a-7adbebfb98e3
-- title:
--   Algebraise Gen: exists iso of compatible thickenings gen
-- statement:
--   The Algebraise Gen construction uses the exists iso of compatible thickenings gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsoPolarisedOfCompatibleThickeningsSquare.lean#L74-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsoPolarisedOfCompatibleThickeningsSquare.lean#L74-L257

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSectionCompatibleSquareThickeningStatement
import Definitions.hex_c6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineCoverSquarePolarisationSectionsStatement
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsoPolarisedOfCompatibleThickeningsSquare
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AlgebraiseGen
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace

theorem GlobalTheory.AlgebraiseGen.exists_iso_of_compatible_thickenings_gen {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsAdicComplete I R] (P P' : PolAV (Spec (CommRingCat.of R))) (M : LB P.A.left) (M' : LB P'.A.left)
    (hM : M.IsLB) (hM' : M'.IsLB)
    (hlim : ∀ n : ℕ, 1 ≤ n → ∀ s : ∀ e : ℕ, LB.Sec (LB.LinComb M (K := Fin 1) (fun _ => (fstG I e P.A).left)
      (fun _ => (n : ℤ))), (∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P.A).left) (z : Z)
        (J : (Z ⟶ P.A.left) → M.ι), Good M z J → sval (s (e + 1)) (r ≫ thickMap R I e P.A) z J = sval (s e) r z J) →
      ∃! σ : H0 M n, ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P.A).left) (z : Z)
        (J : (Z ⟶ P.A.left) → M.ι), Good M z J → sval σ (r ≫ (fstG I e P.A).left) z J = sval (s e) r z J)
    (hlim' : ∀ n : ℕ, 1 ≤ n → ∀ s : ∀ e : ℕ, LB.Sec (LB.LinComb M' (K := Fin 1) (fun _ => (fstG I e P'.A).left)
      (fun _ => (n : ℤ))), (∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P'.A).left) (z : Z)
        (J : (Z ⟶ P'.A.left) → M'.ι), Good M' z J → sval (s (e + 1)) (r ≫ thickMap R I e P'.A) z J = sval (s e) r z J) →
      ∃! σ : H0 M' n, ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P'.A).left) (z : Z)
        (J : (Z ⟶ P'.A.left) → M'.ι), Good M' z J → sval σ (r ≫ (fstG I e P'.A).left) z J = sval (s e) r z J)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hcov : ∀ n : ℕ, n₀ ≤ n → ∃ (κ : Type) (s : κ → H0 M n), (⨆ i, nonzeroLocus (s i) = ⊤) ∧
      ∀ i, IsAffineOpen (nonzeroLocus (s i)))
    (hcov' : ∀ n : ℕ, n₀ ≤ n → ∃ (κ : Type) (s : κ → H0 M' n), (⨆ i, nonzeroLocus (s i) = ⊤) ∧
      ∀ i, IsAffineOpen (nonzeroLocus (s i)))
    (β : ∀ e : ℕ, thickObj R I e P'.A ≅ thickObj R I e P.A)
    (v : ∀ e : ℕ, LB.Iso (M'.pull (fstG I e P'.A).left) (M.pull ((β e).hom.left ≫ (fstG I e P.A).left)))
    (hv : ∀ e, (v e).IsGen)
    (hβ : ∀ e, thickMap R I e P'.A ≫ (β (e + 1)).hom.left = (β e).hom.left ≫ thickMap R I e P.A)
    (hc : ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P'.A).left) (z : Z) (j : M.ι) (j' : M'.ι),
      (fstG I e P.A).left ((β e).hom.left (r z)) ∈ M.U j → (fstG I e P'.A).left (r z) ∈ M'.U j' →
      gw (v (e + 1)) (r ≫ thickMap R I e P'.A) z j (fun _ => j') = gw (v e) r z j (fun _ => j')) :
    ∃ (Φ : P'.A ≅ P.A) (w : LB.Iso M' (M.pull Φ.hom.left)), w.IsGen ∧
    ∀ e : ℕ, (fstG I e P'.A).left ≫ Φ.hom.left = (β e).hom.left ≫ (fstG I e P.A).left ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P'.A).left) (z : Z) (j : M.ι) (j' : M'.ι),
        (fstG I e P.A).left ((β e).hom.left (r z)) ∈ M.U j → (fstG I e P'.A).left (r z) ∈ M'.U j' →
        gw w (r ≫ (fstG I e P'.A).left) z j j' = gw (v e) r z j (fun _ => j') := by sorry
