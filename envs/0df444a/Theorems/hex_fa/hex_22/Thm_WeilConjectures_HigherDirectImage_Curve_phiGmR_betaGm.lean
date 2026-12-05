-- Prove2me | Theorems.hex_fa.hex_22.Thm_WeilConjectures_HigherDirectImage_Curve_phiGmR_betaGm
-- name    : WeilConjectures.HigherDirectImage.Curve.phiGmR_betaGm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:34:27.761196+00:00
-- url     : https://prove2.me/theorems/fa22ba98-36a6-5871-bbd4-efeb20dfb56f
-- title:
--   The isomorphism Z/N ≅ μ_N commutes with pullback of units
-- statement:
--   For a morphism $g$ between bases with compatible primitive $N$-th roots of unity, the maps $\mathbb Z/N\to\mathbb G_m$ given by the roots of unity commute with the pullback of units along $g$.
-- source:
--   Auxiliary lemma of this formalization (étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_bc.Def_WeilConjectures_HigherDirectImage_CurveRootsRing

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))
variable (N : ℕ) [NeZero N] {ζ : R} (hζ : ζ ^ N = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1))
variable {Y : Scheme.{0}} (g : Y ⟶ X) {L : Type} [Field L] (c' : Y ⟶ Spec (.of L))
  (ρ : R →+* L) (hgc : g ≫ s = c' ≫ Spec.map (CommRingCat.ofHom ρ))
variable (hζ' : IsPrimitiveRoot (ρ ζ) N)
include hgc

theorem WeilConjectures.HigherDirectImage.Curve.phiGmR_betaGm :
    phiGmR s N hζ ≫ betaGm g =
      betaConst g (ZN.{0} N) ≫ (smallEtalePushforward g).map (phiGm c' N hζ') := by sorry
