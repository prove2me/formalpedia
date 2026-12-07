-- Prove2me | Theorems.hex_e3.hex_47.Thm_RGC_marcus_spielman_srivastava_signing_dge2
-- name    : RGC.marcus_spielman_srivastava_signing_dge2
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T19:23:25.863987+00:00
-- url     : https://prove2.me/theorems/e347f550-6011-5408-8876-9c728beba13e
-- title:
--   Marcus–Spielman–Srivastava for $d \ge 2$: the one-sided Bilu–Linial signing bound (2015)
-- statement:
--   **Milestone 2.** For every degree $d \ge 2$, every finite $d$-regular graph admits an edge signing whose signed adjacency matrix has all eigenvalues at most $2\sqrt{d-1}$: there exists a signing $s$ with $\mathrm{IsEdgeSigning}\ G\ s$ such that every eigenvalue $z$ of the real signed adjacency matrix satisfies $z \le 2\sqrt{d-1}$ — a one-sided bound with no absolute value.
--
--   The restriction $2 \le d$ is necessary: at $d = 1$ the single edge has signed eigenvalue $1$ under every signing, exceeding the bound $2\sqrt{d-1} = 0$.
--
--   This is the proved weak form of the Bilu--Linial conjecture, established by Marcus, Spielman and Srivastava (Annals 2015) via interlacing families and mixed characteristic polynomials. Together with the symmetry of bipartite spectra it yields Milestone 3; the missing absolute value is exactly what separates the known result from the goal. (Replaces `RGC.marcus_spielman_srivastava_signing`, whose unrestricted form is false at $d = 1$; the old theorem is deprecated.)
-- source:
--   A. Marcus, D. A. Spielman, N. Srivastava, "Interlacing families I: Bipartite Ramanujan graphs of all degrees", Annals of Mathematics 182 (2015), 307-325, https://doi.org/10.4007/annals.2015.182.1.7.

import Definitions.hex_46.hex_22.Def_RGC_Graphs
import Definitions.hex_c6.hex_30.Def_RGC_Signings

open scoped Classical

namespace RGC

/-- **Marcus--Spielman--Srivastava (Interlacing Families I, 2015)** for `2 ≤ d`. Every
finite `d`-regular graph with `d ≥ 2` admits an edge signing whose signed adjacency
matrix has all eigenvalues at most `2 * sqrt(d - 1)` (one-sided bound). Together with
the bipartite symmetry of spectra this proves the weak form of the Bilu--Linial
conjecture and yields infinite families of bipartite Ramanujan graphs of every degree
greater than two. The restriction `2 ≤ d` is necessary: at `d = 1` the single edge has
signed eigenvalue `1` under every signing, while `ramanujanBound 1 = 0`. -/
theorem marcus_spielman_srivastava_signing_dge2 (d : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    ∃ s : Sym2 α → ℤ, IsEdgeSigning G s ∧
      ∀ z ∈ spectrum ℝ (signedAdjMatrixReal G s), z ≤ ramanujanBound d := by
  sorry

end RGC
