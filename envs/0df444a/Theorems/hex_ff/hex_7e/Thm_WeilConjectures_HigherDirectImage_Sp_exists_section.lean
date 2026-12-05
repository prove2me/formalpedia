-- Prove2me | Theorems.hex_ff.hex_7e.Thm_WeilConjectures_HigherDirectImage_Sp_exists_section
-- name    : WeilConjectures.HigherDirectImage.Sp.exists_section
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:32.719571+00:00
-- url     : https://prove2.me/theorems/ff7e9395-9cf3-5836-be47-79fb1a6a3880
-- title:
--   A finite stalk is realized on an affine étale neighbourhood
-- statement:
--   If the stalk $M=F_{\bar s}$ is finite, there are an affine étale neighbourhood $(W,l)$ of $\bar s$ and a homomorphism $\sigma:M\to F(W)$ with $[\sigma m]_{(W,l)}=m$ for all $m$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
  (F : SmallEtaleAbelianSheaf S)
local notation "Φ" => Scheme.pointSmallEtale s

theorem WeilConjectures.HigherDirectImage.Sp.exists_section [Finite (ToType ((Φ).sheafFiber.obj F))] :
    ∃ (W : S.Etale) (_ : IsAffine W.left) (l : (Φ).fiber.obj W)
      (σ : (Φ).sheafFiber.obj F ⟶ F.obj.obj (op W)),
      ∀ m, (Φ).toPresheafFiber W l F.obj (σ m) = m := by sorry
