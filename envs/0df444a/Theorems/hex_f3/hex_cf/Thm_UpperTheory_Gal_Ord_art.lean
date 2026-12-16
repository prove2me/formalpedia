-- Prove2me | Theorems.hex_f3.hex_cf.Thm_UpperTheory_Gal_Ord_art
-- name    : UpperTheory.Gal.Ord.art
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:59:35.77575+00:00
-- url     : https://prove2.me/theorems/f3cfbe6b-5231-5003-bb69-8e19f47cee96
-- title:
--   Ord: art
-- statement:
--   The Ord construction uses the art property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/ArtTangent.lean#L338-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/ArtTangent.lean#L338-L352

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_20.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_ArtTangent
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct

theorem UpperTheory.Gal.Ord.art :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (B : Type) [CommRing B] [IsLocalRing B] [Algebra k B] [Module.Finite k B] (f : ℕ), 0 < f →
      (∀ u v : B →ₐ[k] DualNumber k, (∃ x, TrivSqZeroExt.snd (u x) ≠ 0) → ∃ l : k, ∀ x, TrivSqZeroExt.snd (v x) = l * TrivSqZeroExt.snd (u x)) →
      ((p ^ f : ℕ) : ℕ∞) < Module.length B B →
      ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (τ : T →ₐ[k] DualNumber k) (j : DualNumber k →+* T) (u : B →ₐ[k] T),
        Function.Injective j ∧ (∀ x, j (τ x) = x ^ p ^ f) ∧ ∃ x, TrivSqZeroExt.snd (τ (u x)) ≠ 0 := by sorry
