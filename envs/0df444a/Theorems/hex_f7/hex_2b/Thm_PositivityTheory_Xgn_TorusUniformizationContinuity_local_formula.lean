-- Prove2me | Theorems.hex_f7.hex_2b.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_local_formula
-- name    : PositivityTheory.Xgn.TorusUniformizationContinuity.local_formula
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:03:38.079247+00:00
-- url     : https://prove2.me/theorems/f72bd5bc-2ec7-587a-9e3c-28a38e021e13
-- title:
--   Torus Uniformization Continuity: local formula
-- statement:
--   The Torus Uniformization Continuity construction uses the local formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationContinuous.lean#L105-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationContinuous.lean#L105-L148

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_b9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializes
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
import Definitions.hex_89.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationContinuous
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationContinuity
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.RootHt.ArchB GlobalTheory.CompanionTheory.Ar.RootHt.ArchC

theorem PositivityTheory.Xgn.TorusUniformizationContinuity.local_formula {X : Scheme.{0}} {Ω : Type} [Field Ω] {K : Type} {J : K → Type}
    {y : (Σ k, J k) → Ω} {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    {Li : Type} [AddCommGroup Li] [Module Ω Li] {M : LieModel G ξ Li} (h : LieMetric M y)
    {Z' : Scheme.{0}} {ρ : Z' ⟶ X} {G' : Over Z'} [GrpObj G'] {Φ : G'.left ⟶ G.left} (hΦ : IsGrpPullback G' G ρ Φ)
    {Xc : Type} [AddCommGroup Xc] (u : splitTorus Z' Xc ⟶ G') [IsMonHom u] {r : ℕ}
    (β : Fin r → (Xc →+ ℤ)) (H : (Sp ℂ ⟶ Z') → Matrix (Fin r) (Fin r) ℂ)
    (hH : ∀ (zc : Sp ℂ ⟶ Z') (Mz : LieModel (splitTorus Z' Xc) zc (Xc →+ ℂ)), IsCocharLie Mz →
      ∀ v : Fin r → (epsAt (zc ≫ ρ) ⟶ G), (∀ a, (v a).left = (Mz.pt ((Int.castAddHom ℂ).comp (β a)) ≫ u).left ≫ Φ) →
        H zc = RootHt.gramAt h (zc ≫ ρ) v)
    {R B : Type} [CommRing R] [CommRing B] (x : Sp R ⟶ X) (xV : Sp B ⟶ Z') (φ : R →+* B)
    (hφ : spMap φ ≫ x = xV ≫ ρ) {E : Type} [AddCommGroup E] [Module R E] (MR : LieModel G x E) {n : ℕ}
    (s : Fin n → E) (hs : Submodule.span R (Set.range s) = ⊤) :
    ∃ c : Fin r → Fin n → B, ∀ (g : B →+* ℂ) (z : Sp ℂ ⟶ Z'), spMap g ≫ xV = z →
      ∃ sv : Fin n → (epsAt (z ≫ ρ) ⟶ G), (∀ i, (sv i).left = spMap (dualMap (g.comp φ)) ≫ (MR.pt (s i)).left) ∧
        ∀ a b, H z a b = ∑ i, ∑ j, starRingEnd ℂ (g (c a i)) * g (c b j) * h.ip (z ≫ ρ) (sv i) (sv j) := by sorry
