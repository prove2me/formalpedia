-- Prove2me | Theorems.hex_e7.hex_3e.Thm_WeilConjectures_Etale_higherCompactificationBaseChange_isIso_iff
-- name    : WeilConjectures.Etale.higherCompactificationBaseChange_isIso_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:26.63692+00:00
-- url     : https://prove2.me/theorems/e73e551f-77c2-5367-9cbd-b4169ec6676f
-- title:
--   The compactly supported base change map is the base change map of a direct image
-- statement:
--   Let $j:U\to P$ be an open immersion, $p:P\to S$ proper, and a cartesian square ($g:S'\to S$, $g':P'\to P$, $p':P'\to S'$). For an abelian sheaf $F$ on $U$ and $q\in\mathbb N$, the map $g^*R^qp_*(j_!F)\to R^qp'_*(g'^*j_!F)$ is an isomorphism if and only if the base change map of the higher direct image $R^qp_*$ at the sheaf $j_!F$ is an isomorphism.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d8.hex_9a.Def_WeilConjectures_Etale_HigherCompactificationBaseChange

set_option autoImplicit false
universe u
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.higherCompactificationBaseChange_isIso_iff
    {U P S Pprime Sprime : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (g : Sprime ⟶ S) (gprime : Pprime ⟶ P) (pprime : Pprime ⟶ Sprime)
    (h : IsPullback gprime pprime p g) (q : ℕ)
    (F : SmallEtaleAbelianSheaf U) :
    IsIso (WeilConjectures.Etale.higherCompactificationBaseChange
      j p g gprime pprime h q F) ↔
      IsIso (higherDirectImageBaseChange h q ((shriek j).obj F)) := by sorry
