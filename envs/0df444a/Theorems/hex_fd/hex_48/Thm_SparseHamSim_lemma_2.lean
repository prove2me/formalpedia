-- Prove2me | Theorems.hex_fd.hex_48.Thm_SparseHamSim_lemma_2
-- name    : SparseHamSim.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:08.115057+00:00
-- url     : https://prove2.me/theorems/fd48d101-cfdf-5deb-98aa-0f74f09a07f9
-- title:
--   Lemma 2 — decomposition into $6d^2$ 1-sparse pieces, each queried with $O(\log^*n)$ queries
-- statement:
--   There is an absolute constant $C$ such that the following holds for every $n$ and every $d$. For each label $c=(i,j,\nu)\in\{1,\dots,d\}^2\times\{\text{six values}\}$ (so $m=6d^2$ labels) there is a query procedure $P_c$, fixed independently of $H$ and $f$, such that for every Hermitian $H$ on $\{0,1\}^n$ with at most $d$ nonzero entries per column and every Problem 2 black box $f$ of $H$:
--   * on every input $x$, $P_c$ makes at most $C\max(1,\log^*n)$ queries to $f$ (that is, $C\log^*n$ for $n\ge2$);
--   * there are Hermitian 1-sparse matrices $H_c$ with $H=\sum_c H_c$ such that $x\mapsto P_c(x)$ is a Problem 2 black box of $H_c$.
--
--   That is, $H=\sum_{j=1}^m H_j$ with each $H_j$ 1-sparse, $m=6d^2$, and each query to any $H_j$ can be simulated by $O(\log^*n)$ queries to $H$.
--
--   Differences from the source:
--   - reading: 'each query to any H_j can be simulated by making O(log* n) queries to H' → for each label a fixed (H- and f-independent) adaptive classical query procedure computes the Problem 2 black box of H_j with at most C·max(1, log* n) queries to f, C an absolute constant quantified before n and d; reason: this is what the proof establishes (it computes g(x,i,j,ν) from f with 2(z_n+2) queries, p. 7); the quantum oracle U_g follows by compute–copy–uncompute (p. 8); an O(·) with no constant would be vacuous; max(1, ·) is the usual reading of O(g) where g vanishes (log* 0 = log* 1 = 0 while at least one query is needed when d ≥ 1 with H = diag(1,0) vs 0 on n = 1), and for n ≥ 2 it is exactly C·log* n, so every n is covered
--   - encoding: dimension at most 2^n, rows and columns read as n-bit integers, labels (i, j, ν) with i, j ∈ {1,…,d} → matrices on Fin (2^n) with the integer order; labels Fin d × Fin d × Fin 6 (6d² of them); 0-based indices; reason: a smaller space is the same as Fin (2^n) with zero rows and columns, where f returns (x, 0); same instances
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Lemma 2, p. 6

import Mathlib
import Definitions.hex_2e.hex_b5.Def_SparseHamSim_SparseOracle

namespace SparseHamSim

/-- **Lemma 2** (arXiv:quant-ph/0508139v2, Lemma 2, p. 6). There is an absolute constant `C`
such that for every `n` and every `d` there are query procedures `P_c`, one for each label
`c = (i, j, ν) ∈ [d] × [d] × {six values}` (so `m = 6d²` labels), fixed independently of `H`
and `f`, with the following property. For every Hermitian `H` on `{0,1}^n` (rows and columns the
`n`-bit integers) with at most `d` nonzero entries per column and every Problem 2 black box `f`
of `H`:
* on every input `x`, `P_c` makes at most `C · max(1, log* n)` queries to `f` (this is
  `C · log* n` for `n ≥ 2`; at `n ≤ 1`, where `log* n = 0`, it allows `C` queries); and
* there are Hermitian, 1-sparse matrices `H_c` with `H = ∑_c H_c` such that `x ↦ P_c(x)`
  (computed by querying `f`) is a Problem 2 black box of `H_c` with `d = 1`; i.e. every query to
  `H_c` is simulated by `O(log* n)` queries to `H`. -/
theorem lemma_2 :
    ∃ C : ℕ, ∀ n : ℕ, ∀ d : ℕ,
      ∃ P : Fin d × Fin d × Fin 6 → Fin (2 ^ n) →
          QueryProc (Fin (2 ^ n) × Fin d) (Fin (2 ^ n) × ℂ) (Fin (2 ^ n) × ℂ),
        ∀ (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (f : Fin (2 ^ n) → Fin d → Fin (2 ^ n) × ℂ),
          H.IsHermitian → IsSparseOracle H d f →
            (∀ c x, (P c x).cost (fun q => f q.1 q.2) ≤ C * max 1 (logStar n)) ∧
            ∃ Hc : Fin d × Fin d × Fin 6 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
              (∀ c, (Hc c).IsHermitian ∧ IsOneSparse (Hc c) ∧
                IsSparseOracle (Hc c) 1 (fun x _ => (P c x).run (fun q => f q.1 q.2))) ∧
              ∑ c, Hc c = H := by sorry

end SparseHamSim
