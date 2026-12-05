-- Prove2me | Theorems.hex_fc.hex_a0.Thm_WeilConjectures_Etale_exists_stage_monoFactor_of_limit
-- name    : WeilConjectures.Etale.exists_stage_monoFactor_of_limit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:55.002019+00:00
-- url     : https://prove2.me/theorems/fca03760-8fa1-534f-baf1-af8f09425964
-- title:
--   A factorization through a monomorphism descends to a stage
-- statement:
--   Let $(D_i)$ be a cofiltered diagram of quasi-compact quasi-separated schemes with affine transition maps and limit cone $c$, $i\in I$ with $D_i$ noetherian, and $m:F\to G$, $\beta:L\to G$ morphisms of constructible torsion abelian sheaves on $D_i$. If the pullback of $\beta$ to the limit is a monomorphism and the pullback of $m$ factors through it, then there is $g:k\to i$ such that, on $D_k$, the pullback of $\beta$ is a monomorphism and the pullback of $m$ factors through it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ), cohomology of a limit of qcqs schemes with affine transition maps, p. 75. M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.exists_stage_monoFactor_of_limit {I : Type} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F L G : SmallEtaleAbelianSheaf (D.obj i)} (m : F ⟶ G) (β : L ⟶ G)
    (hF : IsConstructibleTorsion F) (hL : IsConstructibleTorsion L)
    (hG : IsConstructibleTorsion G)
    (hMono : Mono ((smallEtalePullback (c.π.app i)).map β))
    (hFactor : ∃ α, α ≫ (smallEtalePullback (c.π.app i)).map β =
      (smallEtalePullback (c.π.app i)).map m) :
    ∃ (k : I) (g : k ⟶ i)
      (α : (smallEtalePullback (D.map g)).obj F ⟶ (smallEtalePullback (D.map g)).obj L),
      Mono ((smallEtalePullback (D.map g)).map β) ∧
        α ≫ (smallEtalePullback (D.map g)).map β = (smallEtalePullback (D.map g)).map m := by sorry
