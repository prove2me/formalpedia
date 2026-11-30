-- Prove2me | Theorems.hex_fa.hex_8a.Thm_UpperTheory_mayerVietorisConnecting_exists_unique_additive_exact
-- name    : UpperTheory.mayerVietorisConnecting_exists_unique_additive_exact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:02:50.299283+00:00
-- url     : https://prove2.me/theorems/fa8ab672-5ae8-503d-8b32-250e9873a20e
-- title:
--   Upper Theory: mayer Vietoris Connecting exists unique additive exact
-- statement:
--   The Upper Theory construction uses the mayer Vietoris Connecting exists unique additive exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MayerVietorisConnectingExistsUniqueAdditiveExact.lean#L233-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MayerVietorisConnectingExistsUniqueAdditiveExact.lean#L233-L258

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_ba.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainShortExactOfInjectiveTermsStatement
import Definitions.hex_1f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceChainsMayerVietorisShortExactStatement
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExactStatement
import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
open UpperTheory.MVd

theorem UpperTheory.mayerVietorisConnecting_exists_unique_additive_exact :
    ∀ (R : Type) [CommRing R] (F : Shv R) (n : ℤ),
        (∀ {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E), Cover2 R f g →
          (∀ c : H R (pullback f g) F n, ∃ x, IsMVd f g F n c x) ∧
          (∀ c x x', IsMVd f g F n c x → IsMVd f g F n c x' → x = x') ∧
          (∀ c c' x x', IsMVd f g F n c x → IsMVd f g F n c' x' → IsMVd f g F n (c + c') (x + x')) ∧
          (∀ c x, IsMVd f g F n c x → (x = 0 ↔ ∃ a b, c = pull R (pullback.fst f g) F n a - pull R (pullback.snd f g) F n b)) ∧
          (∀ x : H R E F (n + 1), (pull R f F (n + 1) x = 0 ∧ pull R g F (n + 1) x = 0) ↔ ∃ c, IsMVd f g F n c x) ∧
          (∀ a b, pull R (pullback.fst f g) F n a = pull R (pullback.snd f g) F n b ↔ ∃ x, pull R f F n x = a ∧ pull R g F n x = b)) ∧
        ∀ {U V E U' V' E' : Spc} (f : U ⟶ E) (g : V ⟶ E) (f' : U' ⟶ E') (g' : V' ⟶ E') (p : E ⟶ E') (u : U ⟶ U') (v : V ⟶ V')
          (hu : f ≫ p = u ≫ f') (hv : g ≫ p = v ≫ g'), Cover2 R f g → Cover2 R f' g' → ∀ c x, IsMVd f' g' F n c x →
          IsMVd f g F n (pull R (pullback.map f g f' g' u v p hu hv) F n c) (pull R p F (n + 1) x) := by sorry
