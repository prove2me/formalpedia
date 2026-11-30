-- Prove2me | Theorems.hex_e8.hex_b2.Thm_PaceSSSP517_Certified_deterministic_core
-- name    : PaceSSSP517.Certified.deterministic_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:47.160291+00:00
-- url     : https://prove2.me/theorems/e8b20edc-9350-4cba-babd-82edfa08f9dc
-- title:
--   Deterministic core of Theorem 3.6
-- statement:
--   Deterministic part of Theorem 3.6: every legal good sample trace yields all claimed guarantees.
--
--   Assume the standing parameters, a connected graph $G$ and a $(2k-1+\varepsilon)$-spanner $H$. Let $F_1,\dots,F_{R_{\mathrm{wc}}}$ be a legal sample trace of length $R_{\mathrm{wc}}=\lceil11k^2/\varepsilon\rceil$ such that in every round reached without an earlier stop, $W_r\le2\theta Q^{(r)}$ and $|F_r|\le2s$. Let $t_1,\dots,t_R$ be the executed rounds (the virtual run cut after its first stop). Then
--
--   1. every edge fails in at most $6k$ executed rounds;
--   2. $1\le R\le R_{\mathrm{wc}}$ and round $R$ stops;
--   3. the returned tree $T_R\subseteq E$ is connected with $n-1$ edges, realizes $d_R$, and for every vertex $$\mathrm{dist}_G(s_0,x)\le d_R(x)\le(1+\varepsilon)\,\mathrm{dist}_G(s_0,x),$$ where $\mathrm{dist}_G$ is finite and attained;
--   4. the stored violators satisfy $V_R\le\min\{m,Rs/2\}$;
--   5. every executed round has a sample of at most $2s$ edges and a tree with at most $n-1$ edges.
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 7, Theorem 3.6; p. 18, Appendix A.5

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem deterministic_core (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs)
    (hlen : Fs.length = roundCap k ε)
    (hgood : ∀ i < Fs.length,
      (∀ t ∈ (trajectory G H s₀ k ε (Fs.take i)).rounds, t.stopping = false) →
      violatingWeight G (trajectory G H s₀ k ε (Fs.take i))
          (freshProfile G H s₀ (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) ≤
        2 * theta n k ε * (trajectory G H s₀ k ε (Fs.take i)).Q ∧
      (((Fs.getD i ∅) ∩ G.edges).card : ℝ) ≤ 2 * budget n k ε) :
    let ts := execution (trajectory G H s₀ k ε Fs).rounds
    (∀ e ∈ G.edges, failureCount G ts e ≤ 6 * k) ∧
    1 ≤ ts.length ∧ ts.length ≤ roundCap k ε ∧ stopped ts ∧
    (∃ t, ts.getLast? = some t ∧
      t.tree ⊆ G.edges ∧ Connected t.tree ∧ t.tree.card + 1 = n ∧
      ∀ x, edistance G G.edges s₀ x ≠ ⊤ ∧
        (∃ p, IsWalk G.edges s₀ x p ∧ pathCost G p = distance G G.edges s₀ x) ∧
        distance G G.edges s₀ x ≤ t.d x ∧
        t.d x ≤ (1 + ε) * distance G G.edges s₀ x ∧
        edistance G t.tree s₀ x = ENNReal.ofReal (t.d x)) ∧
    Vcount G ts ≤ G.edges.card ∧ (Vcount G ts : ℝ) ≤ ts.length * budget n k ε / 2 ∧
    (∀ t ∈ ts, (t.sample.card : ℝ) ≤ 2 * budget n k ε ∧ t.tree.card + 1 ≤ n) := by sorry

end PaceSSSP517.Certified
