-- Prove2me | Theorems.hex_e7.hex_fd.Thm_Renneson_FormalSteps_unmatched_count
-- name    : Renneson.FormalSteps.unmatched_count
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.578101+00:00
-- url     : https://prove2.me/theorems/e7fd848c-59d6-51c1-bc5d-10c4471950cf
-- title:
--   $d\,V_j$ counts isolated arrows at size $j+1$ and paths at size $j+2$
-- statement:
--   Let $M\ge 1$ be a natural number (`[NeZero M]`) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set, $n=|A|$. Assume $n\ge2$ and that $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$. Let $j\ge2$ be a natural number.
--
--   *Pair classes.* Let $d=n(n-1)/2=\binom n2$ (`pairs n`). For distinct $b,a\in A$, a *full exchange* of $(b,a)$ of rank $r$ is a pair $(P,Q)$ of disjoint $r$-element subsets of $A$ with $2b+\sigma(P)=2a+\sigma(Q)$, where $\sigma$ denotes the sum of the elements; its type is $t=[b\in P]+[a\in Q]$. The match type $\operatorname{mt}(b,a)$ (`matchType`) is $0$ if $2b+u=2a+a'$ for some distinct $u,a'\in A\setminus\{b,a\}$; otherwise it is $1$ if $(b,a)$ has a full exchange of rank $1$ and type $1$; otherwise $2$ if it has one of rank $1$ and type $2$; otherwise $-1$. The helper set is $H_{ba}=\{u\in A:\ 2b+u=2g+a\text{ for some }g\in A\text{ with }b,a,g,u\text{ pairwise distinct}\}$ (`helpers A b a`). The class of $(b,a)$ is $(\operatorname{mt}(b,a),\operatorname{ht}(b,a))$, where the helper tag $\operatorname{ht}(b,a)$ is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty and $|H_{ba}|+|H_{ab}|$ otherwise. For integers $m,j$, the profile coordinate $p_{m,j}$ (`frac (profile A) m j`, i.e. `classP A m j`) is the number of ordered pairs $(b,a)$ of distinct elements of $A$ of class $(m,j)$, divided by $2d$ (real division). Write $V_j=p_{-1,j}$ (`unmatched (profile A) j`): the frequency of pairs with no rank-one exchange and $j$ helpers.
--
--   *Arrow shapes.* For $c\in\mathbb Z/M\mathbb Z$ the domain of the center $c$ is $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`); each $b\in D_c$ is regarded as an arrow (step) $b\to 2b-c$ at $c$, and $|D_c|$ is the size of the center. Put $b_0=b$, $b_{k+1}=2b_k-c$. The arrows followed by another arrow form $\mathrm{St}_c=\{b\in D_c:\ 2b-c\in D_c\}$ (`starts A c`), and the arrows preceded by another arrow form $\mathrm{En}_c=\{2b-c:\ b\in\mathrm{St}_c\}$ (`ends A c`). The isolated arrows at $c$ are $\mathrm{Is}_c=D_c\setminus(\mathrm{St}_c\cup\mathrm{En}_c)$ (`isolated A c`), and the initial arrows are $\mathrm{In}_c=\mathrm{St}_c\setminus\mathrm{En}_c$ (`initial A c`), the arrows that are followed but not preceded, i.e. the first arrows of paths of at least two arrows. For a family $F_c$ of subsets, `amount A F r` is $\sum_{c\in\mathbb Z/M\mathbb Z,\ |D_c|=r}|F_c|$; `isolatedCount A r` and `pathCount A r` are these sums for $F_c=\mathrm{Is}_c$ and $F_c=\mathrm{In}_c$.
--
--   **Statement.**
--   $$d\,p_{-1,j}\;=\;\sum_{c:\ |D_c|=j+1}|\mathrm{Is}_c|\;+\sum_{c:\ |D_c|=j+2}|\mathrm{In}_c|,$$
--   the sums running over centers $c\in\mathbb Z/M\mathbb Z$ (real-valued identity).
--
--   Role: in Section 7.4 the unmatched class $V_j$ ($j\ge2$) consists of isolated arrows at centers of size $j+1$ and of the last steps of paths at centers of size $j+2$ (as many as the first steps). This identity feeds inequality `last` ((E9)), the domain bound `domains` ((E11)), the $n=10$ bound `Layout.atTenThree` ((E12)), and hence `Layout.profile_bounds`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.unmatched_count` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Frequencies.lean#L42-L52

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

namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r j : ℕ}

theorem unmatched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * unmatched (profile A) j =
      isolatedCount A (j+1) + pathCount A (j+2) := by sorry
end
end FormalSteps

end Renneson
