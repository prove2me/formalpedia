-- Prove2me | Theorems.hex_de.hex_c8.Thm_SmoothVDCP_amplify_majority
-- name    : SmoothVDCP.amplify_majority
-- status  : Open
-- author  : @agupte
-- created : 2026-12-12T23:25:28.15391+00:00
-- url     : https://prove2.me/theorems/dec855c6-187f-5624-9ad5-ef27465c0744
-- title:
--   Amplifying a sample-access algorithm from success $2/3$ to $1-2^{-t}$ by majority vote
-- statement:
--   Let $F_0$ be a uniform sample-access circuit family (`SmoothVDCP_SampleFamily`). There are a uniform family $F$ and a constant $K$ such that for all $n\ge1$, $q>1$ and $t\in\mathbb N$:
--   1. if the circuit $F_0$ at $(n,q,0)$ outputs every secret $\mathbf s\in\mathbb Z_q^n$ with probability at least $2/3$, then $F$ at $(n,q,t)$ outputs every secret with probability at least $1-2^{-t}$;
--   2. $F$ at $(n,q,t)$ uses at most $K(t+1)\,m_0$ samples, where $m_0$ is the sample count of $F_0$ at $(n,q,0)$;
--   3. $F$ at $(n,q,t)$ has size at most $K\bigl((t+1)(S_0+nq+1)\bigr)^K$, where $S_0$ is the size of $F_0$ at $(n,q,0)$.
--
--   This is the standard repetition step: run $O(t+1)$ independent copies of $F_0$ on disjoint fresh samples and output the majority answer. The result is model-level and reusable for any sample-access algorithm with constant success above $1/2$.
--
--   **Formalization Note** The cost bounds hold unconditionally; only the success bound depends on the hypothesis about $F_0$. The term $nq$ pays for the reversible majority computation on $n\lceil\log_2q\rceil$-bit answers.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.5, proof of Corollary 4.17 ("Repeating the capped algorithm $O(\log(2/\varepsilon))$ times")

import Mathlib
import Definitions.hex_2a.hex_9d.Def_SmoothVDCP_SampleFamily

namespace SmoothVDCP

/-- **Success amplification by repetition and majority vote**, arXiv:2611.18857v1, §4.5 (proof of
Corollary 4.17: "Repeating the capped algorithm O(log(2/ε)) times"). For every uniform
sample-access family `F₀` there are a uniform family `F` and a constant `K` such that for all
`n ≥ 1`, `q > 1` and `t`: if the circuit `F₀` at `(n, q, 0)` recovers every secret with probability
at least `2/3`, then `F` at `(n, q, t)` recovers every secret with probability at least
`1 - 2^{-t}`; and in any case `F` at `(n, q, t)` uses at most `K (t+1) m₀` samples and has size at
most `K ((t+1)(S₀ + n q + 1))^K`, where `m₀` and `S₀` are the sample count and size of `F₀` at
`(n, q, 0)`. -/
theorem amplify_majority (F₀ : SampleFamily) (hF₀ : F₀.Uniform) :
    ∃ (F : SampleFamily) (K : ℕ), F.Uniform ∧
      ∀ (n q t : ℕ) [NeZero q], 1 ≤ n → 1 < q →
        ((∀ s : Fin n → ZMod q, (2 : ℝ) / 3 ≤ F₀.successProb n q 0 s) →
            ∀ s : Fin n → ZMod q, 1 - (1 / 2 : ℝ) ^ t ≤ F.successProb n q t s) ∧
          F.samples n q t ≤ K * (t + 1) * F₀.samples n q 0 ∧
          F.size n q t ≤ K * ((t + 1) * (F₀.size n q 0 + n * q + 1)) ^ K := by sorry

end SmoothVDCP
