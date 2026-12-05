-- Prove2me | Theorems.hex_e3.hex_05.Thm_WeilConjectures_Etale_exists_eq_zero_of_filtered_constructible_images
-- name    : WeilConjectures.Etale.exists_eq_zero_of_filtered_constructible_images
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:49.810972+00:00
-- url     : https://prove2.me/theorems/e3058e90-bc10-59bb-9d67-14a12bbef39f
-- title:
--   A filtered family of maps of constructible sheaves, zero at every point, has a zero member
-- statement:
--   Let $S$ be noetherian, $M$ a constructible torsion sheaf, $(N_i\xrightarrow{u_i}M)_{i}$ a nonempty family of maps from constructible torsion sheaves, filtered in the sense that for all $i,j$ some $u_k$ factors through $u_i$ and through $u_j$. If for every $t\in S$ some $u_i$ is zero on stalks at $\operatorname{Spec}\kappa(t)^{\mathrm{sep}}$, then some $u_i$ is zero.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.10 (tag 09YU), p. 125. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TopologicalSpace
open WeilConjectures.Etale

theorem WeilConjectures.Etale.exists_eq_zero_of_filtered_constructible_images
    {S : Scheme.{0}} [NoetherianSpace S] {ι : Type} [Nonempty ι]
    {M : SmallEtaleAbelianSheaf S} (hM : IsConstructibleTorsion M)
    (N : ι → SmallEtaleAbelianSheaf S) (hN : ∀ i, IsConstructibleTorsion (N i))
    (u : ∀ i, N i ⟶ M)
    (hdir : ∀ i j, ∃ k, (∃ v : N k ⟶ N i, v ≫ u i = u k) ∧ ∃ w : N k ⟶ N j, w ≫ u j = u k)
    (hpt : ∀ t : S, ∃ i, (sf (Scheme.pointSmallEtale (geomPt S t))).map (u i) = 0) :
    ∃ i, u i = 0 := by sorry
