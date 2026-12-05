-- Prove2me | Theorems.hex_f8.hex_9e.Thm_Algebra_finite_etale_equiv_pi_of_isSepClosed_residue
-- name    : Algebra.finite_etale_equiv_pi_of_isSepClosed_residue
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:01.532175+00:00
-- url     : https://prove2.me/theorems/f89ee867-8bb7-54e1-884b-3e9826c1f7ff
-- title:
--   Finite étale algebras over a strictly henselian local ring are split
-- statement:
--   Let $R$ be a henselian local ring with separably closed residue field and $S$ a finite étale $R$-algebra. Then $S\cong R^n$ as $R$-algebras for some $n$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.7 (tag 04GK), p. 415. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.4 (tag 00U3), p. 384. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Algebra
set_option autoImplicit false
open CategoryTheory TensorProduct
universe u

theorem Algebra.finite_etale_equiv_pi_of_isSepClosed_residue
    (R S : Type u) [hR : CommRing R] [hS : CommRing S]
    [hLocal : HenselianLocalRing R] [hSep : IsSepClosed (IsLocalRing.ResidueField R)]
    [hAlg : Algebra R S] [hFinite : Module.Finite R S] [hEtale : Algebra.Etale R S] :
    ∃ n : ℕ, Nonempty (S ≃ₐ[R] (Fin n → R)) := by sorry
