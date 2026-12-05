-- Prove2me | Theorems.hex_f1.hex_f8.Thm_WeilConjectures_PoincareDuality_Normalization_indEtale_osh
-- name    : WeilConjectures.PoincareDuality.Normalization.indEtale_osh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:59.265311+00:00
-- url     : https://prove2.me/theorems/f1f858d2-f76f-53c5-8420-81b9e4f721af
-- title:
--   The strict henselization of a variety is ind-étale over a finite type algebra
-- statement:
--   For $S_0$ locally of finite type over a field $k$ and a geometric point $s$, any ring isomorphic to $\mathcal O^{sh}_s$ is ind-étale over some finite type $k$-algebra.
-- source:
--   Stacks Project, Tag 0CBM; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.Normalization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.PoincareDuality.Normalization.indEtale_osh {S₀ : Scheme.{0}} {k : Type} [Field k] (σ : S₀ ⟶ Spec (.of k))
    [LocallyOfFiniteType σ] {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S₀)
    {A : Type} [CommRing A] (e : OSh s ≃+* A) :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : Algebra k R₀) (_ : Algebra.FiniteType k R₀)
      (_ : Algebra R₀ A), IndEtale R₀ A := by sorry
