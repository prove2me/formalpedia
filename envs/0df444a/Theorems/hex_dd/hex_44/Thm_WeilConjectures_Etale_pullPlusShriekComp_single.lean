-- Prove2me | Theorems.hex_dd.hex_44.Thm_WeilConjectures_Etale_pullPlusShriekComp_single
-- name    : WeilConjectures.Etale.pullPlusShriekComp_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:18.861239+00:00
-- url     : https://prove2.me/theorems/dd4447f3-3df2-5574-a2e0-02919649b3f9
-- title:
--   The derived composition isomorphism of extensions by zero on a complex concentrated in one degree
-- statement:
--   Let $\iota:X\to Y$ and $k:Y\to Q$ be open immersions, $F$ an abelian étale sheaf on $X$ and $n\in\mathbb Z$. On the complex $F[-n]$ concentrated in degree $n$, the isomorphism $(k\iota)_!\cong k_!\iota_!$ of derived functors on $D^+$ (`pPSC`), followed by $k_!$ of the identification $\iota_!(F[-n])\cong(\iota_!F)[-n]$ and the identification $k_!((\iota_!F)[-n])\cong(k_!\iota_!F)[-n]$ (`exactPlusSingleNatIso`), equals the identification $(k\iota)_!(F[-n])\cong((k\iota)_!F)[-n]$ followed by the shifted single complex of the sheaf isomorphism $(k\iota)_!F\cong k_!\iota_!F$ (`shriekCompIso`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (the derived functor of an exact functor is computed termwise). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_89.Def_WeilConjectures_Etale_PullPlusShriekCompSingleDefs

attribute [local instance] WeilConjectures.Etale.r2csShriekLimits WeilConjectures.Etale.r2csShriekColimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.pullPlusShriekComp_single {X Y Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι]
    (k : Y ⟶ Q) [IsOpenImmersion k] (F : SmallEtaleAbelianSheaf X) (n : ℤ) :
    (pPSC ι k).hom.app ((DerivedCategory.Plus.singleFunctor _ n).obj F) ≫
        (pullPlus (shriek k)).map ((exactPlusSingleNatIso (shriek ι) n).hom.app F) ≫
        (exactPlusSingleNatIso (shriek k) n).hom.app ((shriek ι).obj F) =
      (exactPlusSingleNatIso (shriek (ι ≫ k)) n).hom.app F ≫
        (DerivedCategory.Plus.singleFunctor _ n).map ((shriekCompIso ι k).hom.app F) := by sorry
