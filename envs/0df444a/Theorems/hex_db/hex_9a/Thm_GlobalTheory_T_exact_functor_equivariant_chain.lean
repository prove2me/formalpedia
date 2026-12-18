-- Prove2me | Theorems.hex_db.hex_9a.Thm_GlobalTheory_T_exact_functor_equivariant_chain
-- name    : GlobalTheory.T.exact_functor_equivariant_chain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:50:03.751823+00:00
-- url     : https://prove2.me/theorems/db9a4bc0-0e0e-5a61-9cc3-0a023095afd2
-- title:
--   T: exact functor equivariant chain
-- statement:
--   The T construction uses the exact functor equivariant chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExactFunctorEquivariantChainStatement.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExactFunctorEquivariantChainStatement.lean#L20-L23

import Mathlib
import Definitions.hex_2f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactFunctorEquivariantChain
import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_e8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactFunctorEquivariantChainStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exact_functor_equivariant_chain : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] {B : Vert.Model O} {Λ : Type} [CommRing Λ] {o : ℕ} (Q : EqChain p B Λ o) {ι : Type} (φ : ι → ι) (P : ι → (AM B Λ ⥤ B.X.Modules)) [∀ τ, (P τ).PreservesZeroMorphisms] (hlin : ∀ τ (M : AM B Λ) (g : Γ(B.X, ⊤)), IsAdd M → (P τ).map (smulA M g) = smulHom ((P τ).obj M) g) (hex : ∀ τ (S : ShortComplex (AM B Λ)), S.ShortExact → IsAdd S.X₁ → IsAdd S.X₂ → IsAdd S.X₃ → (S.map (P τ)).ShortExact) (hcok : ∀ τ {M N : AM B Λ} (f : M ⟶ N), IsAdd M → IsAdd N → Nonempty ((P τ).obj (cokernel f) ≅ cokernel ((P τ).map f))) (hvb : ∀ τ (E : EPres B Λ), ∃ r, GlobalTheory.VB.IsVB ((P τ).obj E.E) r ∧ GlobalTheory.VB.IsVB ((P τ).obj E.E') r ∧ IsIso (B.genRes.map ((P τ).map E.ψ))) (hfrob : ∀ τ (M : AM B Λ), IsAdd M → Nonempty ((P (φ τ)).obj (frobA p Q.hp M) ≅ (frobFun p Q.hp).obj ((P τ).obj M))) (hret : ∀ τ (M : AM B Λ), IsAdd M → ∃ (i : (P τ).obj M ⟶ M.V) (q : M.V ⟶ (P τ).obj M), i ≫ q = 𝟙 _) (hdiv : ∀ n < o, ∃ c : Γ(B.X, ⊤), Q.g = Q.γ n ^ p ^ n * c), ∃ Ch : Chain p B φ o, Ch.π = Q.π ∧ Ch.g = Q.g ∧ ∀ τ,
      (∃ r vb vb' iso, Ch.lw τ = ⟨r, (P τ).obj Q.lw.E, (P τ).obj Q.lw.E', vb, vb', (P τ).map Q.lw.ψ, iso⟩) ∧
      (∃ r vb vb' iso, Ch.oo τ = ⟨r, (P τ).obj Q.oo.E, (P τ).obj Q.oo.E', vb, vb', (P τ).map Q.oo.ψ, iso⟩) := by sorry
