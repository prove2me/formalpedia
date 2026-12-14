-- Prove2me | Theorems.hex_e2.hex_f6.Thm_Renneson_FormalDomains_two_centers
-- name    : Renneson.FormalDomains.two_centers
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:56.304778+00:00
-- url     : https://prove2.me/theorems/e2f619f9-df52-5344-afd8-4fcfdeec1632
-- title:
--   Lemma 6.2: a size-six center excludes a second center of size 4, 5 or 6
-- statement:
--   Let $M\ge1$ be an integer (`[NeZero M]`) and $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$ and element sum $\sigma(A)$. For a *center* $c\in\mathbb{Z}/M\mathbb{Z}$ put $s_c(b)=2b-c$ (`step c b`) and let $D_c=\{b\in A:\ s_c(b)\in A\}$ (`domain A c`) be its *domain*: the inputs of the arrows $b\to 2b-c$ joining two elements of $A$, so that $|D_c|$ is the number of arrows at $c$. Assume:
--
--   1. $A$ is *valid* (`Valid`): whenever multiplicities $m(a)\in\mathbb{Z}_{\ge0}$ $(a\in A)$ satisfy $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$, then $m(a)=1$ for every $a\in A$ (the only $n$-element multiset of elements of $A$ with sum $\sigma(A)$ is $A$ itself); and doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ forces $x=y$. These two conditions together are the hypothesis `Board A`.
--   2. $M<2^n$.
--   3. Every center $c'$ with $|D_{c'}|=6$ has at most two inputs $b\in D_{c'}$ with $s_{c'}(b)\in D_{c'}$ (at most two two-arrow paths; this set is `starts A c'`).
--   4. $c\neq d$ are centers with $|D_c|=6$, and the size $t=|D_d|$ and $n$ satisfy one of: $t=6$ and $10\le n\le14$; $t=5$ and $10\le n\le12$; $t=4$ and $n=10$.
--
--   Then the hypotheses are contradictory:
--   $$|D_c|=6,\quad c\ne d,\quad (|D_d|,n)\in\{6\}\times[10,14]\ \cup\ \{5\}\times[10,12]\ \cup\ \{(4,10)\}\qquad\Longrightarrow\qquad\text{False}.$$
--
--   Role: this is Lemma 6.2 (simultaneous centers), proved by the joint payment argument of Section 6.4: words are scored by how many copies of $(c+d,2)$ they can absorb by splitting outputs, and the inequality (D5) is contradicted by explicit mask counts in the 23 parameter cases. Hypothesis 3 is needed only in the case $t=4$, $n=10$, where it forces the domain of $d$ into the outputs of $c$. The theorem supplies the final contradiction of the formal proof of the injective classification (Theorem 2.1): the remaining argument (Sections 7–9 and the large-$n$ count) shows that a valid non-basic set with injective doubling, $n\ge6$ and $M<2^n$ must contain such a pair of centers, while hypothesis 3 comes from the center lemma `centers_of_no_four`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalDomains.two_centers` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalDomains/Main.lean#L37-L45

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalDomains
open Finset FormalExchange FormalCenters Joint
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M}

theorem two_centers (board : Board A) (short : M < 2^A.card)
    (paths : ∀ c, (domain A c).card = 6 → (starts A c).card ≤ 2)
    (hne : c ≠ d) (hc : (domain A c).card = 6)
    (range : ((domain A d).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
      ((domain A d).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨
      ((domain A d).card = 4 ∧ A.card = 10)) : False := by sorry
end
end FormalDomains

end Renneson
