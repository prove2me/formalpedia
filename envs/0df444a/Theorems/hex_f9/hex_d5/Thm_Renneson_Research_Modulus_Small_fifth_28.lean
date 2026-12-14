-- Prove2me | Theorems.hex_f9.hex_d5.Thm_Renneson_Research_Modulus_Small_fifth_28
-- name    : Renneson.Research.Modulus.Small.fifth_28
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:03.757925+00:00
-- url     : https://prove2.me/theorems/f9d589fa-ff20-51ed-8315-9e691fd2aa0d
-- title:
--   Valid five-label sets modulo 28 with a valid split lift are binary (kernel certificate)
-- statement:
--   Fix $m=28$, so that lifts live in $\mathbb Z/56\mathbb Z$. An $n$-element set $X\subseteq\mathbb Z/N\mathbb Z$ is *valid* if the only multiset of $n$ elements of $X$ whose sum equals $\sigma(X)=\sum_{x\in X}x$ in $\mathbb Z/N\mathbb Z$ is $X$ itself.
--
--   **Acceptance and the anchored search.** For a modulus $N\ge1$ and a list $(x_0,\dots,x_j)$ of natural numbers below $N$ (the only lists tested here), the Boolean test `accepts` declares the list *acceptable modulo $N$* when, for every entry $a$, the residue of $x_0+\dots+x_j$ modulo $N$ is not the sum modulo $N$ of any multiset of $j+1$ entries drawn, with repetition, from the list with one occurrence of $a$ removed (the attainable residues are computed as bit masks, `layer`). For distinct entries this says precisely that $\{x_0,\dots,x_j\}\subseteq\mathbb Z/N\mathbb Z$ is valid, because a rival multiset of the same size must miss some element; a list with a repeated entry is never acceptable. The enumeration `anchored`, written $\mathcal A_k(N)$, lists all strictly increasing sequences $0=x_0<x_1<\dots<x_k\le N-1$ all of whose prefixes $(x_0,\dots,x_j)$, $1\le j\le k$, are acceptable modulo $N$; it appends one entry at a time and discards a candidate as soon as its prefix fails. Since subsets of valid sets are valid, $\mathcal A_k(N)$ consists exactly of the increasing listings of the valid $(k+1)$-subsets of $\mathbb Z/N\mathbb Z$ that contain $0$.
--
--   **Binary test.** For $X=(x_0,\dots,x_4)\in\mathcal A_4(m)$, `binaryTest` holds when there are entries $y,z$ of $X$ such that $u=(z-y)\bmod m$ satisfies $\gcd(u,m)=1$ and $\big(y+(2^i-1)u\big)\bmod m$ is an entry of $X$ for $i=0,1,2,3,4$. As $u$ is a unit and $0,1,3,7,15$ are distinct modulo $m$, this says that $X=\{v+u\,2^i:0\le i<5\}$ with $v=y-u$, i.e. $X$ is the image of $B_5=\{1,2,4,8,16\}$ under the affine permutation $x\mapsto ux+v$ of $\mathbb Z/m\mathbb Z$.
--
--   **Lift test.** `liftTest` (through `choices`) holds when for some choice $y_i\in\{x_i,\,x_i+m\}$, $i=0,\dots,4$, the six-entry list $(m,y_0,\dots,y_4)$ is acceptable modulo $2m$. Since $x_0=0$ and lists with a repeated entry are never acceptable, this means: there are integers $0\le y_i<2m$ with $y_i\equiv x_i\pmod m$ ($1\le i\le4$) such that $\{0,m,y_1,\dots,y_4\}$ is a valid $6$-subset of $\mathbb Z/2m\mathbb Z$. In the language of Section 2.1 this is a valid antipodal lift of $X$ in which the label $0$ splits into the pair $\{0,m\}$ and every other label keeps one preimage.
--
--   **Statement.** `classified` at $m=28$ is the Boolean conjunction over all $X\in\mathcal A_4(m)$ of "binary test or not lift test", and it evaluates to true:
--   $$\forall X\in\mathcal A_4(28):\qquad \operatorname{binary}_{28}(X)\ \lor\ \neg\operatorname{lift}_{28}(X).$$
--   Equivalently, every valid $5$-subset of $\mathbb Z/28\mathbb Z$ containing $0$ that has a valid lift $\{0,28,y_1,\dots,y_4\}\subseteq\mathbb Z/56\mathbb Z$ as above is a unit multiple of $B_5$ plus a translation, in the explicit form found by the binary test. The proof is an exhaustive finite check: the Lean kernel evaluates the Boolean expression itself, running the whole enumeration in natural-number and list arithmetic.
--
--   Role: this is one of three certificates, for $m=28,30,31$ (that is, $m=2^5-2^j$ with $j=2,1,0$); this one is $m=28$, $j=2$. They settle the six-label step of the projection argument of Section 2.1. Let $A$ be a valid $6$-subset of $\mathbb Z/2m\mathbb Z$ with $m<32$ on which doubling is not injective. Then $A$ contains an antipodal pair, which a translation moves to $\{0,m\}$, and its projection modulo $m$ is a valid $5$-set containing $0$; the five-label emptiness certificates force $m\in\{28,30,31\}$. The projection lies in $\mathcal A_4(m)$ and passes the lift test by construction, so this certificate shows it is binary at deficit $2^j$, and the binary-lift lemma of Section 2.1 carries that form up to $A$. This is the base of the induction that classifies valid sets below $2^n$ for $n\ge6$ (Theorem 1.2) and hence gives Theorem 1.1. It replaces, by direct search, the paper's use of the table in Section 2.2 at five labels, including the check that the four extra classes at $(n,M)=(5,30)$ have no further valid lift.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.Small.fifth_28` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalReduction/Certificates.lean#L21-L21

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace Research.Modulus.Small

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem fifth_28 : classified 28 = true := by sorry
end Research.Modulus.Small

end Renneson
