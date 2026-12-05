-- Prove2me | Theorems.hex_e4.hex_b1.Thm_WeilConjectures_Etale_Embed_exists_locData
-- name    : WeilConjectures.Etale.Embed.exists_locData
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:16.36664+00:00
-- url     : https://prove2.me/theorems/e4b1dc36-72d3-5f22-8a95-4a6bf8baeca4
-- title:
--   A constructible torsion sheaf is locally constant along specializations near a point
-- statement:
--   Let $G$ be a constructible torsion abelian sheaf on $X_{ét}$ (universe $u$) and $x\in X$. There is an open $O\ni x$ such that for every specialization $x\rightsquigarrow y$ with $y\in O$ there are a morphism $q:W\to X$, points $w_1\rightsquigarrow w_2$ of $W$ over $x$ and $y$, and a finite abelian group $E$ with $q^{*}G$ isomorphic to the sheaf of locally constant $E$-valued functions, such that every geometric point over $y$ lifts to $W$ at $w_2$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.Embed.exists_locData {X : Scheme.{u}} {G : SmallEtaleAbelianSheaf X}
    (hG : IsConstructibleTorsion G) (x : X) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y →
      ∃ (W : Scheme.{u}) (q : W ⟶ X) (w₁ w₂ : W) (E : Ab.{u + 1})
        (_ : (smallEtalePullback q).obj G ≅ LocConstU.LC (X := W) E),
        Finite (ToType E) ∧ q w₁ = x ∧ q w₂ = y ∧ w₁ ⤳ w₂ ∧
        ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X), s default = y →
          ∃ l : Spec (.of Ω) ⟶ W, l ≫ q = s ∧ l default = w₂ := by sorry
