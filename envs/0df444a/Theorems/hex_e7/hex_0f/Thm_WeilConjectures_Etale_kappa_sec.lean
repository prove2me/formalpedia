-- Prove2me | Theorems.hex_e7.hex_0f.Thm_WeilConjectures_Etale_kappa_sec
-- name    : WeilConjectures.Etale.kappa_sec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:11:52.315532+00:00
-- url     : https://prove2.me/theorems/e70f6d0f-5313-5282-9a50-f60d06388bdc
-- title:
--   Restriction exchange for the square $(1,s,sk,k)$ with $k$ open and closed
-- statement:
--   Let $s:M\to X$ be any morphism, $k:X\to Q$ an open and closed immersion, $H$ the cartesian square $(sk)\circ1=k\circ s$ and $G$ an abelian étale sheaf on $M$. The inverse of the cartesian identification `restrCartesianPushforwardIso k (s ≫ k) s 𝟙 H.flip` at $G$, followed by $k^*$ of the inverse of $(ks)_*\cong k_*s_*$ and by the identification `ShriekFin.rho k` at $s_*G$, equals $s_*$ of $1_M^*G\cong G$ (`restrIdIso`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.kappa_sec {M X Q : Scheme.{0}} (s : M ⟶ X) (k : X ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k]
    (H : IsPullback (𝟙 M) s (s ≫ k) k) (G : SmallEtaleAbelianSheaf M) :
    (restrCartesianPushforwardIso k (s ≫ k) s (𝟙 M) H.flip).inv.app G ≫
        (restr k).map ((smallEtalePushforwardComp s k).inv.app G) ≫
        (ShriekFin.rho k).hom.app ((smallEtalePushforward s).obj G) =
      (smallEtalePushforward s).map ((restrIdIso M).hom.app G) := by sorry
