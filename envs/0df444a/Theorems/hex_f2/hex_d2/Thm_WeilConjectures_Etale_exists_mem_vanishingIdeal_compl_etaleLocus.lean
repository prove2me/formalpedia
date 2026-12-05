-- Prove2me | Theorems.hex_f2.hex_d2.Thm_WeilConjectures_Etale_exists_mem_vanishingIdeal_compl_etaleLocus
-- name    : WeilConjectures.Etale.exists_mem_vanishingIdeal_compl_etaleLocus
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:19.037102+00:00
-- url     : https://prove2.me/theorems/f2d2b3dd-8e55-55fb-b69d-f3eacc21d9e4
-- title:
--   An element of S vanishing on the non-étale locus
-- statement:
--   Let $C$ be finitely presented over $B_2$ and $S\subseteq C$ multiplicative such that $C$ is étale over $B_2$ at every prime disjoint from $S$. Some $x\in S$ lies in the vanishing ideal of the complement of the étale locus.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

theorem WeilConjectures.Etale.exists_mem_vanishingIdeal_compl_etaleLocus (B₂ C : Type) [CommRing B₂] [CommRing C]
    [Algebra B₂ C] [Algebra.FinitePresentation B₂ C] (S : Submonoid C)
    (h : ∀ (Q : Ideal C) [Q.IsPrime], Disjoint (Q : Set C) S → Algebra.IsEtaleAt B₂ Q) :
    ∃ x ∈ S, x ∈ PrimeSpectrum.vanishingIdeal (Algebra.etaleLocus B₂ C)ᶜ := by sorry
