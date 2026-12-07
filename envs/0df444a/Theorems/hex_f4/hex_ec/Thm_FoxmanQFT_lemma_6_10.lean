-- Prove2me | Theorems.hex_f4.hex_ec.Thm_FoxmanQFT_lemma_6_10
-- name    : FoxmanQFT.lemma_6_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:15.019489+00:00
-- url     : https://prove2.me/theorems/f4ecdc9e-4bb6-5cbf-ac26-2ac7efb5b61c
-- title:
--   Lemma 6.10 — bridge extensions for $P_n(d)$
-- statement:
--   There are absolute constants $C,k$ such that for $B=P_{n-1}(d)\subseteq A=P_n(d)$ (paper's basis, $\delta=d^{-1/2}|A|\le1/2$) and $0<\varepsilon\le1$, the maps
--   $$G_1(\widetilde{\mathrm{FT}}_B|b\rangle)=\widetilde{\mathrm{FT}}_A|d^{(n-\mathrm{cc}(D))/2}b_{n-1}D\rangle,\qquad G_2(\widetilde{\mathrm{FT}}_B|b\rangle)=\widetilde{\mathrm{FT}}_A|d^{(n-\mathrm{cc}(D))/2}Db_{n-1}\rangle\qquad\text{(6.64), (6.65)}$$
--   for all $b=d^{(n-1-\mathrm{cc}(D))/2}D\in\mathcal B(B)$ are implemented to operator norm error $C|A|^k(\delta+\varepsilon)$ by operators $\tilde G_1,\tilde G_2$, each implementable with $\tilde O(n^2(n+\log d+\log1/\varepsilon))$ one- and two-qubit gates.
--
--   Differences from the source:
--   - reading: quantum circuits, gate complexity, `implemented to operator norm error` (no model fixed, p. 14, p. 36) → circuits of arbitrary one- and two-qubit unitary gates; gate complexity = number of gates; |σ,P,Q⟩ stored by the bit strings of P and Q, all other qubits |0⟩ before and after; `implemented to error η` = ‖U J_in − J_out X‖_∞ ≤ η; reason: the cost model of the captain brief; arbitrary two-qubit gates make the log(1/ε) dependence meaningful
--   - reading: Õ(f), hiding polylog(n), poly log log d, poly log log(1/ε) (p. 36) → C·f·log(2+f)^k with absolute C, k quantified before every parameter; reason: explicit form of the paper's soft-O; log(2+f)^k dominates the hidden factors
--   - reading: O(poly(|A|)·x) → C·|A|^k·x with absolute C, k quantified before n, r, s, d, ε; reason: explicit constants, uniform over the families as the paper's O(·) is
--   - reading: δ = d^{−1/2}|A| with d ≫ poly(|A|) (pp. 29, 68) → hypothesis d^{−1/2}|A| ≤ 1/2; reason: the regime the proofs need (Lemma A.4 needs ε < 1); the paper's O-bounds are asymptotic in it
--   - reading: `the isometry F(...)` defined on Fourier states of basis elements → the linear map on the span of these states given by the displayed values, error measured on that span as ‖F̃v − Fv‖₂ ≤ η‖v‖₂ for every linear combination v; reason: F is defined only on these states and is not asserted to be an isometry
--   - reading: `can be implemented ... by operators G̃ (H̃). Both can be implemented with Õ(...) gates` → ∃ an operator, implemented to error C|A|^kε by a circuit within the gate bound, that is within C|A|^k(δ+ε) of the map on the span; reason: the two halves of the statement
--   - encoding: F̃T_A|d^{(n−cc(D))/2} b_{n−1} D⟩ → the scaled basis element of the product diagram; reason: the scale factor is that of (4.10) for the product
--   - encoding: P_{n−1}(d) ⊆ P_n(d) → stated with n + 1 in place of n; reason: n ≥ 1 is needed for B to exist
--   - encoding: the members of a chain on their own columns → all members inside n columns, missing columns being vertical strands; pn(D) = 0 in B_k ↔ pn = (number of strands) in n columns; reason: an isomorphic copy; scales and Fourier norms agree (n − cc(D) is unchanged by adding strands)
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 6.10, p. 47

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Lemma 6.10 (arXiv:2605.05337v2, p. 47). There are absolute constants `C, k` such that for
`B = P_{n-1}(d) ⊆ A = P_n(d)` (written with `n + 1` in place of `n`; paper's basis along the chain
(5.23); `d` in the semisimple range; regime `δ = d^{-1/2} |A| ≤ 1/2`) and every `0 < ε ≤ 1`: the maps
`G_1(F̃T_B|b⟩) = F̃T_A|d^{(n-cc(D))/2} b_{n-1} D⟩` (6.64) and
`G_2(F̃T_B|b⟩) = F̃T_A|d^{(n-cc(D))/2} D b_{n-1}⟩` (6.65), for all basis elements
`b = d^{(n-1-cc(D))/2} D ∈ B(B)` (the right-hand sides are the scaled basis elements of the product
diagrams) and extended linearly, are implemented to operator norm error `C |A|^k (δ + ε)` on
`span F̃T_B(B(B))` by operators `G̃_1`, `G̃_2`, each of which is implemented (to error `C |A|^k ε`) by
circuits of one- and two-qubit gates with gate complexity `Õ(n² (n + log d + log(1/ε)))`. -/
theorem lemma_6_10 :
    ∃ (C : ℝ) (k : ℕ), ∀ (n d : ℕ) (ε : ℝ), 2 * (n + 1) < d + 2 → 0 < ε → ε ≤ 1 →
      (Nat.card (partitionLevel (n + 1) (2 * n + 2)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
      ∀ G : ChainGT (2 * n + 2) (partitionLevel (n + 1)) d (partitionBratteli (n + 1)), IsPaperBasisPartition G →
      (∃ Gt : Matrix (G.F (2 * n + 2) le_rfl).Idx (G.F (2 * n) (by omega)).Idx ℂ,
        (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
          (c.size : ℝ) ≤ softO C k (((n + 1 : ℕ) : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) + Real.log d + Real.log (1 / ε))) ∧
          Implements w c (fourierBits shapeBits (G.F (2 * n) (by omega)))
            (fourierBits shapeBits (G.F (2 * n + 2) le_rfl)) Gt
            (C * (Nat.card (partitionLevel (n + 1) (2 * n + 2)) : ℝ) ^ k * ε)) ∧
        ∀ (f : partitionLevel (n + 1) (2 * n) → partitionLevel (n + 1) (2 * n + 2)), (∀ D, (f D).1 = comp (bridgeGen (n + 1) n) D.1) →
        ∀ c : partitionLevel (n + 1) (2 * n) → ℂ,
          vnorm (Gt *ᵥ combo ((G.F (2 * n) (by omega)).FTtilde (diagBasis (partitionLevel (n + 1) (2 * n)) d))
                c id -
              combo ((G.F (2 * n + 2) le_rfl).FTtilde (diagBasis (partitionLevel (n + 1) (2 * n + 2)) d)) c f) ≤
            C * (Nat.card (partitionLevel (n + 1) (2 * n + 2)) : ℝ) ^ k *
              ((Nat.card (partitionLevel (n + 1) (2 * n + 2)) : ℝ) / Real.sqrt d + ε) *
              vnorm (combo ((G.F (2 * n) (by omega)).FTtilde (diagBasis (partitionLevel (n + 1) (2 * n)) d)) c id)) ∧
      (∃ Gt : Matrix (G.F (2 * n + 2) le_rfl).Idx (G.F (2 * n) (by omega)).Idx ℂ,
        (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
          (c.size : ℝ) ≤ softO C k (((n + 1 : ℕ) : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) + Real.log d + Real.log (1 / ε))) ∧
          Implements w c (fourierBits shapeBits (G.F (2 * n) (by omega)))
            (fourierBits shapeBits (G.F (2 * n + 2) le_rfl)) Gt
            (C * (Nat.card (partitionLevel (n + 1) (2 * n + 2)) : ℝ) ^ k * ε)) ∧
        ∀ (f : partitionLevel (n + 1) (2 * n) → partitionLevel (n + 1) (2 * n + 2)), (∀ D, (f D).1 = comp D.1 (bridgeGen (n + 1) n)) →
        ∀ c : partitionLevel (n + 1) (2 * n) → ℂ,
          vnorm (Gt *ᵥ combo ((G.F (2 * n) (by omega)).FTtilde (diagBasis (partitionLevel (n + 1) (2 * n)) d))
                c id -
              combo ((G.F (2 * n + 2) le_rfl).FTtilde (diagBasis (partitionLevel (n + 1) (2 * n + 2)) d)) c f) ≤
            C * (Nat.card (partitionLevel (n + 1) (2 * n + 2)) : ℝ) ^ k *
              ((Nat.card (partitionLevel (n + 1) (2 * n + 2)) : ℝ) / Real.sqrt d + ε) *
              vnorm (combo ((G.F (2 * n) (by omega)).FTtilde (diagBasis (partitionLevel (n + 1) (2 * n)) d)) c id)) := by sorry

end FoxmanQFT
