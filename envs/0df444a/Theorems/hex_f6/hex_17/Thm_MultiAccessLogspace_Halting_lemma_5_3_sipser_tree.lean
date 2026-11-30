-- Prove2me | Theorems.hex_f6.hex_17.Thm_MultiAccessLogspace_Halting_lemma_5_3_sipser_tree
-- name    : MultiAccessLogspace.Halting.lemma_5_3_sipser_tree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:35:30.483561+00:00
-- url     : https://prove2.me/theorems/f617d2b7-4a61-5efa-ba59-b22ca35201a0
-- title:
--   Lemma 5.3: the configurations leading to $u_{\mathrm{acc}}$ form a tree
-- statement:
--   This is the structural claim behind Sipser's search in the proof of Lemma 5.3: the configurations that lead to the accepting configuration form a tree rooted at it.
--
--   Let $V$ be a set of configurations, and let $f$ be the partial successor map, so $f(v)$ is the unique successor of $v$, or undefined if $v$ halts. Let $u_{\mathrm{acc}}\in V$ be a halting configuration, so $f(u_{\mathrm{acc}})$ is undefined. Let $S\subseteq V$ (in the paper, the configurations whose random-tape head is at a position less than $N$), and let $G''$ be the set of $v$ from which $u_{\mathrm{acc}}$ is reachable along a path $v=f^0(v),f^1(v),\dots,f^n(v)=u_{\mathrm{acc}}$ that stays inside $S$. Then:
--
--   1. every $v\in G''$ with $v\ne u_{\mathrm{acc}}$ has a successor $f(v)$, and $f(v)\in G''$ (its parent);
--   2. $G''$ contains no cycle: $f^m(v)\ne v$ for all $v\in G''$ and $m\ge1$;
--   3. for $v\in G''$, the length $n$ with $f^n(v)=u_{\mathrm{acc}}$ is unique.
--
--   Hence $G''$ is a tree rooted at $u_{\mathrm{acc}}$ with edges oriented from child to parent. This is why a depth-first search from $u_{\mathrm{acc}}$ that follows edges backwards needs no visited set, and why it halts whenever $G''$ is finite.
--
--   **Formalization Note** The successor map is `f : V → Option V`, and $f^n$ is the $n$-fold iterate of `Option.bind · f` on `Option V`.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.3, proof of Lemma 5.3 (PDF p. 13): "This graph G'' is a tree, rooted at u_acc, in which edges are oriented from child to parent."

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_5_3_sipser_tree {V : Type} (f : V → Option V) (S : Set V) (r : V) (hr : f r = none) :
    let g : Option V → Option V := fun o => o.bind f
    let G2 : Set V := {v | ∃ n, g^[n] (some v) = some r ∧ ∀ i ≤ n, ∃ w ∈ S, g^[i] (some v) = some w}
    (∀ v ∈ G2, v ≠ r → ∃ w ∈ G2, f v = some w) ∧
    (∀ v ∈ G2, ∀ m, 0 < m → g^[m] (some v) ≠ some v) ∧
    (∀ v ∈ G2, ∀ n n', g^[n] (some v) = some r → g^[n'] (some v) = some r → n = n') := by sorry

end MultiAccessLogspace.Halting
