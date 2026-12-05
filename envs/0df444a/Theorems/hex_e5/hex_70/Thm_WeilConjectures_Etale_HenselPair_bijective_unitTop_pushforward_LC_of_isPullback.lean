-- Prove2me | Theorems.hex_e5.hex_70.Thm_WeilConjectures_Etale_HenselPair_bijective_unitTop_pushforward_LC_of_isPullback
-- name    : WeilConjectures.Etale.HenselPair.bijective_unitTop_pushforward_LC_of_isPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:09:33.039348+00:00
-- url     : https://prove2.me/theorems/e5704def-a7d0-5bb2-bdb7-73daaa047f58
-- title:
--   Global sections of a finite pushforward of locally constant functions from a cartesian square
-- statement:
--   Let $A$ be a ring, $I$ an ideal, $\pi:X'\to\operatorname{Spec}A$ finite and $Z'=X'\times_{\operatorname{Spec}A}\operatorname{Spec}A/I$ with projection $g':Z'\to X'$. If pulling back locally constant $M$-valued functions along $g'$ is bijective, then the unit map $F(\operatorname{Spec}A)\to(i^{*}F)(\operatorname{Spec}A/I)$ on global sections, $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$ is bijective for $\pi_*\mathcal{LC}_M$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.HenselPair
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u v
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [CommRing A] (I : Ideal A) (M : Ab.{u + 1})

theorem WeilConjectures.Etale.HenselPair.bijective_unitTop_pushforward_LC_of_isPullback {X' Z' : Scheme.{u}}
    (π : X' ⟶ Spec (CommRingCat.of A)) [IsFinite π] {g' : Z' ⟶ X'}
    {f' : Z' ⟶ Spec (CommRingCat.of (A ⧸ I))} (h : IsPullback g' f' π (specMk I))
    (hg' : Function.Bijective (lcComap M g')) :
    Function.Bijective (unitTop I ((smallEtalePushforward π).obj (LocConstU.LC M))) := by sorry
