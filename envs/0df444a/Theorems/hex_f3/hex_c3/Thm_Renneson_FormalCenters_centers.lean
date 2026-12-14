-- Prove2me | Theorems.hex_f3.hex_c3.Thm_Renneson_FormalCenters_centers
-- name    : Renneson.FormalCenters.centers
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:56.109108+00:00
-- url     : https://prove2.me/theorems/f3c395ae-8795-5f4b-ac72-c54f8d547c7b
-- title:
--   Center lemma assembled from cost estimates at every translate
-- statement:
--   Let $M\ge1$ be an integer (`[NeZero M]`) and $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$; write $\sigma(X)$ for the sum of the elements of a finite set $X$. For a *center* $c\in\mathbb{Z}/M\mathbb{Z}$ put $s_c(b)=2b-c$ (`step c b`) and let $D_c=\{b\in A:\ s_c(b)\in A\}$ (`domain A c`) be its *domain*: the inputs of the arrows $b\to 2b-c$ joining two elements of $A$, so that $|D_c|$ is the number of arrows at $c$. Assume:
--
--   1. $A$ is *valid* (`Valid`): whenever multiplicities $m(a)\in\mathbb{Z}_{\ge0}$ $(a\in A)$ satisfy $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$, then $m(a)=1$ for every $a\in A$ (the only $n$-element multiset of elements of $A$ with sum $\sigma(A)$ is $A$ itself); and doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ forces $x=y$. These two conditions together are the hypothesis `Board A`.
--   2. $M<2^n$.
--   3. (`NoFour A`) no center has four consecutive distinct labels: there are no $c,b$ such that $b,\ s_c(b),\ s_c^2(b),\ s_c^3(b)$ all lie in $A$ and are pairwise distinct. (Formally: whenever $b,\ s_c(b),\ s_c^2(b)\in D_c$, which says exactly that the four elements lie in $A$, they are not pairwise distinct.)
--   4. (`CenterCosts`) For every $c$, the translate $A'=A-c=\{x-c:\ x\in A\}$ (`shift A c`) satisfies:
--      - (a) (`Sharp`) for every finite family $(P_i,Q_i)_{i\in I}$ of pairs of disjoint subsets of $A'$, pairwise distinct as pairs, with $|P_i|=|Q_i|$ and a common displacement $\sigma(P_i)-\sigma(Q_i)=z$: at most three indices have $|P_i|=2$; and if moreover $|P_i|\ge2$ for all $i$, then $\sum_{i\in I}2^{-|P_i|-|Q_i|}\le\frac{67}{256}+e-e\cdot\#\{i:|P_i|=2\}$ for both $e=0$ and $e=\frac{3}{512}$;
--      - (b) for every *anchor* $g$ of $A'$ (`Anchor`), meaning $0\notin A'$, $g\in A'$, $2g\in A'$, $4g\notin A'$ and $4g\neq0$: with $E=A'\setminus\{g,2g\}$, let $\mathcal R_g$ be the set of pairs $(P,Q)$ of disjoint subsets of $E$ of one of the kinds C: $|Q|=|P|+1$, $\sigma(Q)-\sigma(P)=4g$; D: $|Q|=|P|+1$, $\sigma(Q)-\sigma(P)=5g$; F: $|Q|=|P|+2$, $\sigma(Q)-\sigma(P)=6g$; and let $w(g)=\sum_{(P,Q)\in\mathcal R_g}\omega(P,Q)\,2^{-|P|-|Q|}$, with weight $\omega=2$ on pairs of kind C and $\omega=1$ otherwise. Then $w(g)\le\frac{135}{232}$;
--      - (c) for every anchor $g$ of $A'$: if $E$ contains $i,j$ with $j-i=4g$, then $w(g)\le\frac12$.
--
--   **Conclusion** (`SixBound A` and `FewPaths A`). Every center has at most six arrows, and at a center with exactly six arrows at most two arrows have an output that is again an input:
--   $$\forall c\in\mathbb{Z}/M\mathbb{Z}:\qquad |D_c|\le6\qquad\text{and}\qquad |D_c|=6\ \Longrightarrow\ \bigl|\{b\in D_c:\ s_c(b)\in D_c\}\bigr|\le2 .$$
--   The last set (`starts A c`) consists of the first inputs of the two-arrow paths $b\to s_c(b)\to s_c^2(b)$.
--
--   In the formal statement the kinds C, D, F are the rules with $(m,k)=(3,2),(4,3),(4,2)$, i.e. pairs with $m+|P|=k+|Q|$ and $\sigma(Q)-\sigma(P)=(2m-k)g$; $w(g)$ is the weighted mass of this family (`measure`, weights `wt`), and the premise of (c) says that the family `flat` of rules $(4,4)$ (kind B: $|Q|=|P|$, $\sigma(Q)-\sigma(P)=4g$) contains a rule with $|P|=1$.
--
--   Role: this is the closing step of the center lemma (Lemma 5.1). A center with at least seven arrows, or with six arrows and three two-arrow starts, is translated to $0$; an anchor $g$ is chosen, and the gap inequality (C1) on the exterior subsets is played against the cost bounds: (a) is Lemma 4.1(i), controlling the balanced family B, and (b), (c) are the bounds $w\le135/232$ and $w\le1/2$ of Section 5.3; together they force $2^n\le M$. Hypothesis 4 is discharged for every valid set with injective doubling in `centers_of_no_four`, the form used by the rest of the proof.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalCenters.centers` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalCenters/Bound.lean#L81-L89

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

namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable [NeZero M]

theorem centers (board : Board A) (short : M < 2^A.card) (noFour : NoFour A)
    (costs : ∀ c, CenterCosts (shift A c)) : SixBound A ∧ FewPaths A := by sorry
end
end FormalCenters

end Renneson
