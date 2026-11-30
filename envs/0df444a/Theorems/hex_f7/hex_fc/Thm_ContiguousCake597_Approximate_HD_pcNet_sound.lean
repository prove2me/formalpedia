-- Prove2me | Theorems.hex_f7.hex_fc.Thm_ContiguousCake597_Approximate_HD_pcNet_sound
-- name    : ContiguousCake597.Approximate.HD.pcNet_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:00.556293+00:00
-- url     : https://prove2.me/theorems/f7fc2657-6eab-4f79-94e4-e0d47851089c
-- title:
--   DFHM §3.2: satisfying assignments yield StrongSperner solutions
-- statement:
--   Let $I$ be a StrongSperner instance on $[M]^N$ satisfying the boundary conditions, with $N\ge1$ and $M\ge2$. Let $C$ be a well-formed circuit that computes the labeling $\lambda$ of $I$ on unary codes: on $N\cdot M$ bits, output $i$ of $C$ equals $[\lambda(z)]_i$, where $z_i$ is the number of ones in block $i$ (with $0$ read as $1$).
--
--   Then for every assignment $x$ satisfying the network built from $C$ in Kleene semantics, the points of suitable copies $k<3NM^2$ form a StrongSperner solution of $I$. These are the copies all of whose leaves are pure.
--
--   This combines DFHM Lemmas 3.2–3.6:
--   1. purification leaves at most $NM$ bad copies;
--   2. good copies evaluate $\lambda$ correctly;
--   3. the counting network sorts the pure values weakly;
--   4. selection lets at most one original input per coordinate be impure, so the good copies' points are pairwise at $\ell_\infty$-distance at most $1$;
--   5. the boundary conditions force all labels to be covered.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149v3, §3.2 Lemmas 3.2–3.6 and §4.5.2 Theorem 4.23 / Figure 2, Corollary 2.3; cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_96.hex_b6.Def_ContiguousCake597_Approximate_HDPC

namespace ContiguousCake597.Approximate.HD

theorem pcNet_sound (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M)
    (hn : C.n = N * M) (hN' : N ≤ C.n) (I : SSInst) (hIN : I.N = N) (hIw : ∀ i, I.w i = M)
    (hlam : ∀ bs : List Bool, bs.length = N * M → ∀ i : Fin N,
      (C.eval bs).getD i.val false = I.lab (fun j => unaryDec N M bs (Fin.cast hIN j)) (Fin.cast hIN.symm i))
    (hB : I.Boundary) (x : ℕ → Option Bool) (hx : KSat (pcNet C N M) x) :
    ∃ X : List (Fin I.N → ℕ), I.Sol X ∧
      ∀ y ∈ X, ∃ k < 3 * N * M * M, y = fun j => pcPoint N M x k (Fin.cast hIN j) := by sorry

end ContiguousCake597.Approximate.HD
