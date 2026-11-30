-- Prove2me | Theorems.hex_eb.hex_39.Thm_RhoMin_alt_to_arc
-- name    : RhoMin.alt_to_arc
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:48:12.271936+00:00
-- url     : https://prove2.me/theorems/eb39f002-8535-4fc6-b8e9-cddc143e6258
-- title:
--   Orientation Lemma: a PC path is a directed path in one of its two directions
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   Suppose $\sigma$ is **parity-preserving**: $\sigma(i) \equiv i \pmod 2$ for all $i$. Let $D_\sigma$ be the digraph on $[n]$ in which every P-edge is directed away from its even end and every V-edge away from its odd end.
--
--   Let $x_0, x_1, \dots, x_k$ be a sequence of vertices whose steps alternate in colour, the first step having colour $c$. If $c$ is V exactly when $x_0$ is odd, then every step $x_{i-1} \to x_i$ is an arc of $D_\sigma$. Otherwise every reversed step $x_i \to x_{i-1}$ is an arc of $D_\sigma$.
--
--   Hence every PC path, read in one of its two directions, is a directed path of $D_\sigma$.
--
--   **Formalization Note** The permutation is accompanied by a function $f : \mathbb N \to \mathbb N$ with $f(i) = \sigma(i)$ for $i < n$ and $f(u) \equiv u \pmod 2$ for all natural numbers $u$; the digraph is `Arc f` on $\mathbb N$ and the path is mapped to its list of natural-number positions.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 5, Lemma 3.2 (Orientation), first sentence

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {n : ℕ}

theorem RhoMin.alt_to_arc (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (σ i).val = f i.val)
    (hpar : ∀ u, f u % 2 = u % 2) :
    ∀ (l : List (Fin n)) (x : Fin n) (c : Bool), Alt σ c (x :: l) →
      (c = decide (x.val % 2 = 1) → Walk (Arc f) ((x :: l).map Fin.val)) ∧
      (c = !decide (x.val % 2 = 1) → Walk (fun u v => Arc f v u) ((x :: l).map Fin.val)) := by sorry
