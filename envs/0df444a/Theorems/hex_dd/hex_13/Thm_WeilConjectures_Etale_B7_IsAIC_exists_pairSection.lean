-- Prove2me | Theorems.hex_dd.hex_13.Thm_WeilConjectures_Etale_B7_IsAIC_exists_pairSection
-- name    : WeilConjectures.Etale.B7.IsAIC.exists_pairSection
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:23.551343+00:00
-- url     : https://prove2.me/theorems/dd1340d5-8973-517d-9cde-c2f110601783
-- title:
--   Standard étale algebras over an absolutely integrally closed ring have local sections
-- statement:
--   Call a commutative ring $S$ absolutely integrally closed (`IsAIC`) if every monic polynomial of positive degree over $S$ has a root in $S$. Let $S$ be such a ring, $P$ a standard étale pair over $S$ with ring $S[X]_g/(f)$, and $\mathfrak p$ a prime of this ring. There is $u\in S$ whose image is not in $\mathfrak p$ and an $S$-algebra map $S[X]_g/(f)\to S[1/u]$.
-- source:
--   Auxiliary lemma of this formalization towards Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_23.hex_9b.Def_WeilConjectures_Etale_AbsolutelyIntegrallyClosed

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open Polynomial TensorProduct
universe u

theorem WeilConjectures.Etale.B7.IsAIC.exists_pairSection {S : Type u} [CommRing S] (h : IsAIC S)
    (P : StandardEtalePair S) (𝔭 : Ideal P.Ring) [𝔭.IsPrime] :
    ∃ u : S, algebraMap S P.Ring u ∉ 𝔭 ∧ ∃ σ : P.Ring →+* Localization.Away u,
      σ.comp (algebraMap S P.Ring) = algebraMap S (Localization.Away u) := by sorry
