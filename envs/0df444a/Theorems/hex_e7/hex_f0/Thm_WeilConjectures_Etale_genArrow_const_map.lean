-- Prove2me | Theorems.hex_e7.hex_f0.Thm_WeilConjectures_Etale_genArrow_const_map
-- name    : WeilConjectures.Etale.genArrow_const_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:00.318152+00:00
-- url     : https://prove2.me/theorems/e7f0da0b-bc0a-535e-9137-36d84d4889a0
-- title:
--   The generator maps are natural in the coefficients
-- statement:
--   For $f:Q\to R$, $\varphi:\mathbb Z/N\to\mathbb Z/N'$ with $\varphi(1)=k\cdot1$: $\texttt{genArrow}(f,N)$ followed by $R_!(\varphi)$ equals $Q_!(\varphi)$ followed by $\texttt{genArrow}(f,N')$.
--   For an étale $Q\to X$, $G(Q)=Q_!(\mathbb Z/N)$ (`genSheaf Q N`) has the canonical section `eSec Q N`; for $f:Q\to R$ over $X$, `genArrow f N` $:G(Q)\to G(R)$ is the map sending the canonical section of $Q$ to the restriction of that of $R$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.7, p. 139; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.8, p. 266. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_7f.Def_WeilConjectures_Etale_GenArrow
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
universe u
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.genArrow_const_map {Q R : X.Etale} (f : Q ⟶ R) {N N' : ℕ} (φ : zmodAb.{u} N ⟶ zmodAb.{u} N') (k : ℤ)
    (hk : φ (ULift.up 1) = k • ULift.up 1) :
    genArrow f N ≫ (shriek R.hom).map ((constantSheaf (smallEtaleSiteTopology R.left) Ab.{u + 1}).map φ) =
      (shriek Q.hom).map ((constantSheaf (smallEtaleSiteTopology Q.left) Ab.{u + 1}).map φ) ≫ genArrow f N' := by sorry
