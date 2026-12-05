-- Prove2me | Theorems.hex_f6.hex_55.Thm_WeilConjectures_Etale_shriekHigherNatIso_zero_readH0_prime
-- name    : WeilConjectures.Etale.shriekHigherNatIso_zero_readH0_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:32:48.358154+00:00
-- url     : https://prove2.me/theorems/f655cb8a-d3d7-5064-8d61-3eb329178329
-- title:
--   Degree-zero reading of compactly supported direct image, degree written $2(0+0)$
-- statement:
--   Same statement as `shriekHigherNatIso_zero_readH0`, with the degree written $2\cdot(0+0)$: for $j:X\to P$ an open immersion, $p:P\to S$ and $\Lambda$ on $X$, the identification `shriekHigherNatIso j p (2 * (0 + 0))` followed by $R^0p_*\cong p_*$ equals $H^0(Rp_*\varepsilon_j)$ followed by $\rho_p$.
--   $\rho_F$ denotes the reading $H^0(R^+F(M[0]))\cong R^0F(M)\cong F(M)$ of a left exact functor in degree $0$ (`rightDerivedPlusReadNatIso`, `rightDerivedZeroIsoSelf`), and $\varepsilon$ the identification of an exact functor with single complexes (`exactPlusSingleNatIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_41.Def_WeilConjectures_Etale_ShriekHigherNatIsoZeroReadH0Defs

attribute [local instance] WeilConjectures.Etale.znhShriekLimits

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.shriekHigherNatIso_zero_readH0_prime {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    (Λ : SmallEtaleAbelianSheaf X) :
    (shriekHigherNatIso j p (2 * (0 + 0))).hom.app Λ ≫ (higherDirectImageZeroIso p).hom.app ((shriek j).obj Λ) =
      (Hp _ (((2 * (0 + 0) : ℕ)) : ℤ)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ)) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward p) (2 * (0 + 0))).hom.app ((shriek j).obj Λ) ≫
        (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app ((shriek j).obj Λ) := by sorry
