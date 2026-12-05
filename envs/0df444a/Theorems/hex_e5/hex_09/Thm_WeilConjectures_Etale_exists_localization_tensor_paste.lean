-- Prove2me | Theorems.hex_e5.hex_09.Thm_WeilConjectures_Etale_exists_localization_tensor_paste
-- name    : WeilConjectures.Etale.exists_localization_tensor_paste
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:18.422242+00:00
-- url     : https://prove2.me/theorems/e509a5d7-8804-58fd-8e39-80331f3d41aa
-- title:
--   Pasting a localization with an étale base change
-- statement:
--   Let $H$ be an $A$-algebra, $M\subseteq A$, $R$ the localization of $H$ at the image of $M$ with a compatible map $O\to R$ from an $A$-algebra $O$, $O_2=O\otimes_AA_2$, $B$ an $O$-algebra with $O_2$ étale over $B$, and $R_1=R\otimes_OB$. There is $T$, the localization of $H\otimes_AA_2$ at the image of $M$, étale over $R_1$, with compatible maps.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.15 (tag 00DK), p. 25. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.Etale.exists_localization_tensor_paste (A H O R A₂ O₂ B R₁ : Type) [CommRing A] [CommRing H]
    [CommRing O] [CommRing R] [CommRing A₂] [CommRing O₂] [CommRing B] [CommRing R₁]
    [Algebra A H] [Algebra A O] [Algebra H R] [Algebra O R] [Algebra A R] [IsScalarTower A H R]
    [IsScalarTower A O R] (M : Submonoid A) [IsLocalization (M.map (algebraMap A H)) R]
    [Algebra A A₂] [Algebra A₂ O₂] [Algebra A O₂] [Algebra O O₂] [IsScalarTower A A₂ O₂]
    [IsScalarTower A O O₂] [Algebra.IsPushout A O A₂ O₂]
    [Algebra O B] [Algebra B R₁] [Algebra O R₁] [Algebra R R₁] [IsScalarTower O B R₁]
    [IsScalarTower O R R₁] [Algebra.IsPushout O B R R₁]
    [Algebra B O₂] [IsScalarTower O B O₂] [Algebra.Etale B O₂] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra (H ⊗[A] A₂) T) (_ : Algebra H T)
      (_ : IsScalarTower H (H ⊗[A] A₂) T) (_ : Algebra R T) (_ : IsScalarTower H R T)
      (_ : Algebra R₁ T) (_ : IsScalarTower R R₁ T),
      IsLocalization ((M.map (algebraMap A H)).map (algebraMap H (H ⊗[A] A₂))) T ∧
        Algebra.Etale R₁ T := by sorry
