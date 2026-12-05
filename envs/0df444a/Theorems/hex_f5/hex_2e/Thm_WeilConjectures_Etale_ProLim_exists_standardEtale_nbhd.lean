-- Prove2me | Theorems.hex_f5.hex_2e.Thm_WeilConjectures_Etale_ProLim_exists_standardEtale_nbhd
-- name    : WeilConjectures.Etale.ProLim.exists_standardEtale_nbhd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:16.12353+00:00
-- url     : https://prove2.me/theorems/f52ec42f-5443-52b3-914d-be8cb16d8ef5
-- title:
--   Étale algebras are locally standard étale
-- statement:
--   For an étale ring map $\varphi:A\to R$ and a prime $\mathfrak q$ of $R$, there are a standard étale pair $P$ over $A$, a ring map $\beta:R\to P$ over $A$ and a prime of $P$ lying over $\mathfrak q$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Proposition 144.4 (tag 00UE): an étale ring map is locally standard étale, p. 388. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
universe u

theorem WeilConjectures.Etale.ProLim.exists_standardEtale_nbhd {A R : Type u} [CommRing A] [CommRing R] (φ : A →+* R)
    (hφ : φ.Etale) (q : Ideal R) [q.IsPrime] :
    ∃ (P : StandardEtalePair A) (β : R →+* P.Ring), β.comp φ = algebraMap A P.Ring ∧
      ∃ 𝔭 : Ideal P.Ring, 𝔭.IsPrime ∧ 𝔭.comap β = q := by sorry
