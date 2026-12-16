-- Prove2me | Theorems.hex_e1.hex_92.Thm_Sublemma_MO_mo_229999
-- name    : Sublemma.MO.mo_229999
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:15.948839+00:00
-- url     : https://prove2.me/theorems/e192d71d-1e6f-5a49-9e6d-a8b60636bc07
-- title:
--   Replacing a member of a finite family by a superset
-- statement:
--   Let $R\subseteq I$ be finite families of finite sets, with $A\in R$, $B\in I\setminus R$ and $A\subseteq B$. Find $R'\subseteq I$ of the same size as $R$ containing $B$ but not $A$, with $\bigcup R\subseteq\bigcup R'$.
-- source:
--   https://mathoverflow.net/questions/229999

import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_229999 : ∀ {S : Type*} [DecidableEq S] (I R : Finset (Finset S)) (A B : Finset S)
    (_hR : R ⊆ I)
    (_hA : A ∈ R)
    (_hB : B ∈ I)
    (_hB' : B ∉ R)
    (_hAB : A ⊆ B),
    ∃ R' : Finset (Finset S), R' ⊆ I ∧ R'.card = R.card ∧
      A ∉ R' ∧ B ∈ R' ∧ R.biUnion id ⊆ R'.biUnion id := by sorry
end Sublemma.MO
