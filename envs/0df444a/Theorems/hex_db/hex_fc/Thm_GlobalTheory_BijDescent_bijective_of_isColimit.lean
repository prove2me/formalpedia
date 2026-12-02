-- Prove2me | Theorems.hex_db.hex_fc.Thm_GlobalTheory_BijDescent_bijective_of_isColimit
-- name    : GlobalTheory.BijDescent.bijective_of_isColimit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:21.791067+00:00
-- url     : https://prove2.me/theorems/dbfc6ebd-5284-551a-9d15-e1d9ada81c5c
-- title:
--   Bij Descent: bijective of is Colimit
-- statement:
--   The Bij Descent construction uses the bijective of is Colimit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveBaseChangeDescendsFilteredColimit.lean#L101-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveBaseChangeDescendsFilteredColimit.lean#L101-L165

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_7b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFiltered
import Definitions.hex_d7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeDescendsFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.BijDescent

theorem GlobalTheory.BijDescent.bijective_of_isColimit : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{0}) (c : Cocone F),
    IsColimit c → ∀ (j : J) (R S : Type) [CommRing R] [CommRing S]
    [Algebra (F.obj j) R] [Algebra (F.obj j) S] [Algebra.FinitePresentation (F.obj j) R]
    [Algebra.FinitePresentation (F.obj j) S] (φ : R →ₐ[F.obj j] S), φ.toRingHom.Finite →
    (letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra;
      Function.Bijective (Algebra.TensorProduct.map (AlgHom.id c.pt c.pt) φ)) →
    ∃ (k₀ : J) (f₀ : j ⟶ k₀), ∀ (k : J) (f : k₀ ⟶ k),
      letI : Algebra (F.obj j) (F.obj k) := (F.map (f₀ ≫ f)).hom.toAlgebra;
      Function.Bijective (Algebra.TensorProduct.map (AlgHom.id (F.obj k) (F.obj k)) φ) := by sorry
