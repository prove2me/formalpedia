-- Prove2me | Theorems.hex_e5.hex_62.Thm_FoxmanQFT_lemma_D_6
-- name    : FoxmanQFT.lemma_D_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:57.070307+00:00
-- url     : https://prove2.me/theorems/e562b52f-075e-555b-9457-dccb04d25f4c
-- title:
--   Lemma D.6 — the $+1$ eigenspace of $\lambda(b_i)$ in the orthogonal form
-- statement:
--   Take the paper's orthogonal-form basis of the partition algebra along the chain (5.23), an irrep $\lambda$, a bridge generator $b_i$ and a Bratteli path $P$; let $[P]$ be the class of $P$ under $\sim_{2i}$ (paths agreeing with $P$ off level $2i$).
--
--   1. If $P(2i-1)\neq P(2i+1)$, then $\lambda(b_i)|Q\rangle=0$ for all $Q\in[P]$.
--   2. If $P(2i-1)=P(2i+1)$, then $\lambda(b_i)$ has exactly one $+1$ eigenvector supported on $[P]$, up to scaling.
--
--   This is the structure used by Algorithm 2 to replace the non-unitary $\lambda(b_{n-1})$ by the preparation of an eigenvector.
--
--   Differences from the source:
--   - generalization: λ an irrep of P_n(d) (paths of length 2n) → every top level m ≤ 2n of the chain (5.23), so P_n(d) (m = 2n) and P_{n−1/2}(d) (m = 2n − 1); reason: the proof is the same; the proof of Lemma F.4 applies the lemma to P_{n−1/2}(d); specializes at m = 2n
--   - reading: exactly one +1 eigenvector supported on [P], up to scaling → the space of +1 eigenvectors supported on [P] has dimension 1; reason: the meaning of `up to scaling`
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma D.6, p. 65

import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis

namespace FoxmanQFT

open SemisimpleQFT

/-- Lemma D.6 (arXiv:2605.05337v2, p. 65). Take the paper's orthogonal-form basis of the partition
algebra along the chain (5.23) (`P_n(d)` is the level `m = 2n`; the statement is made for every top
level `m ≤ 2n`, which includes `P_{n-1/2}(d)` at `m = 2n - 1`), a bridge generator `b_i`
(`1 ≤ i`, `2i + 1 ≤ m`) and a Bratteli path `P`; `[P]` is the class of `P` under `∼_{2i}` (paths
agreeing with `P` at every level except `2i`).
1. If `P(2i-1) ≠ P(2i+1)`, then `λ(b_i)|Q⟩ = 0` for all `Q ∈ [P]`.
2. If `P(2i-1) = P(2i+1)`, then `λ(b_i)` has exactly one `+1` eigenvector supported on `[P]`, up
   to scaling: the `+1` eigenvectors supported on `[P]` form a one-dimensional space. -/
theorem lemma_D_6 (n m d i : ℕ) (hd : 2 * n < d + 2) (hm : m ≤ 2 * n) (hi : 1 ≤ i)
    (him : 2 * i + 1 ≤ m) (G : ChainGT m (partitionLevel n) d (partitionBratteli n))
    (hG : IsPaperBasisPartition G) (D : partitionLevel n m) (hD : D.1 = bridgeGen n i)
    (P : (partitionBratteli n).Path m) :
    (lv P (2 * i - 1) ≠ lv P (2 * i + 1) →
      ∀ Q : (partitionBratteli n).Path m, AgreeExcept P Q (· = 2 * i) →
        ∀ R : (partitionBratteli n).Path m, repAt G m le_rfl D R Q = 0) ∧
    (lv P (2 * i - 1) = lv P (2 * i + 1) →
      Module.finrank ℂ (supportedEigen (repAt G m le_rfl D)
        (fun Q => AgreeExcept P Q (· = 2 * i)) 1) = 1) := by sorry

end FoxmanQFT
