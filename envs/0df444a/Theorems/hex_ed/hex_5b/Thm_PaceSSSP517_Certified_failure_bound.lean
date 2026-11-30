-- Prove2me | Theorems.hex_ed.hex_5b.Thm_PaceSSSP517_Certified_failure_bound
-- name    : PaceSSSP517.Certified.failure_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:14.824362+00:00
-- url     : https://prove2.me/theorems/ed5b5938-e607-4245-9bf5-4ba816c3c208
-- title:
--   Each edge fails in at most $5.3k+1$ rounds
-- statement:
--   Failure count of a single edge on the good event (proof of Theorem 3.6, 'Failure count').
--
--   Assume the standing parameters, a connected graph and a $(2k-1+\varepsilon)$-spanner $H$. Consider a legal sample trace of $R$ rounds, $1\le R\le R_{\mathrm{wc}}=\lceil 11k^2/\varepsilon\rceil$, in which none of the first $R-1$ rounds stops, and in each of the first $R-1$ rounds the conclusion of the sampling lemma holds: $W_j\le2\theta Q^{(j)}$. Then every edge $e\in E$ fails in at most
--   $$5.3\,k+1$$
--   of the $R$ rounds.
--
--   The proof charges non-bulk failures to the potential (Lemma 3.5) and uses that an edge failing in a bulk round is stored and never fails again (Lemma 3.1).
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 18, Appendix A.5, paragraph 'Failure count'

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem failure_bound (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs)
    (hpos : 1 ≤ Fs.length) (hcap : Fs.length ≤ roundCap k ε)
    (hns : ∀ t ∈ (trajectory G H s₀ k ε Fs).rounds.dropLast, t.stopping = false)
    (hgood : ∀ i < Fs.length - 1,
      violatingWeight G (trajectory G H s₀ k ε (Fs.take i))
        (freshProfile G H s₀ (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) ≤
        2 * theta n k ε * (trajectory G H s₀ k ε (Fs.take i)).Q) :
    ∀ e ∈ G.edges,
      (failureCount G (trajectory G H s₀ k ε Fs).rounds e : ℝ) ≤ 53 / 10 * k + 1 := by sorry

end PaceSSSP517.Certified
