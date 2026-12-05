-- Prove2me | Theorems.hex_ee.hex_43.Thm_WeilConjectures_Etale_genArrow_comp
-- name    : WeilConjectures.Etale.genArrow_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:59.548751+00:00
-- url     : https://prove2.me/theorems/ee43d824-fc63-5f93-affb-4512ac3c9c6b
-- title:
--   The generator maps are compatible with composition
-- statement:
--   For étale $Q,R,S$ over $X$, $f:Q\to R$, $g:R\to S$ and $N$: $\texttt{genArrow}(fg)=\texttt{genArrow}(f)\circ\texttt{genArrow}(g)$.
--   For an étale $Q\to X$, $G(Q)=Q_!(\mathbb Z/N)$ (`genSheaf Q N`) has the canonical section `eSec Q N`; for $f:Q\to R$ over $X$, `genArrow f N` $:G(Q)\to G(R)$ is the map sending the canonical section of $Q$ to the restriction of that of $R$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.7, p. 139; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.8, p. 266. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_7f.Def_WeilConjectures_Etale_GenArrow
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
universe u
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.genArrow_comp {Q R S : X.Etale} (f : Q ⟶ R) (g : R ⟶ S) (N : ℕ) :
    genArrow (f ≫ g) N = genArrow f N ≫ genArrow g N := by sorry
