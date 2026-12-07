-- Prove2me | Theorems.hex_e2.hex_c7.Thm_FoxmanQFT_lemma_6_9
-- name    : FoxmanQFT.lemma_6_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:05.783361+00:00
-- url     : https://prove2.me/theorems/e2c70ae9-71ac-54a0-bc99-c6d8ba65a992
-- title:
--   Lemma 6.9 — point and bridge extensions for $P_n(d)$ (corrected: $\mathrm{pn}(D)=0$)
-- statement:
--   There are absolute constants $C,k$ such that for $B=P_{n-1}(d)\subseteq A=P_n(d)$ (paper's basis, $\delta=d^{-1/2}|A|\le1/2$) and the basis elements $b=d^{(n-1-\mathrm{cc}(D))/2}D\in\mathcal B(B)$ with $\mathrm{pn}(D)=0$, each of the maps
--   $$F_1(\widetilde{\mathrm{FT}}_B|b\rangle)=\widetilde{\mathrm{FT}}_A|d^{(n-2-\mathrm{cc}(D))/2}Dp_n\rangle,\quad F_2(\widetilde{\mathrm{FT}}_B|b\rangle)=\widetilde{\mathrm{FT}}_A|d^{(n-1-\mathrm{cc}(D))/2}b_{n-1}Dp_n\rangle,$$
--   $$F_3(\widetilde{\mathrm{FT}}_B|b\rangle)=\widetilde{\mathrm{FT}}_A|d^{(n-1-\mathrm{cc}(D))/2}Dp_nb_{n-1}\rangle,\quad F_4(\widetilde{\mathrm{FT}}_B|b\rangle)=\widetilde{\mathrm{FT}}_A|d^{(n-\mathrm{cc}(D))/2}b_{n-1}Dp_nb_{n-1}\rangle$$
--   (6.56)–(6.59) is implemented up to operator norm error $C|A|^k\delta$ by the corresponding map of (6.60)–(6.63):
--   $$\tilde F_1|\varnothing,P,Q\rangle=|\varnothing,P_{\le2n-4}\circ\varnothing\circ\varnothing\circ\varnothing\circ\varnothing,\,Q_{\le2n-4}\circ\varnothing\circ\varnothing\circ\varnothing\circ\varnothing\rangle,$$
--   and $\tilde F_2,\tilde F_3,\tilde F_4$ with $\varnothing\circ\square\circ\varnothing\circ\varnothing$ appended to the row path, the column path, or both.
--
--   Differences from the source:
--   - correction: for any basis element b ∈ B(B) → b = d^{(n−1−cc(D))/2}D with pn(D) = 0; reason: the restatement Lemma F.3 (p. 71) has this hypothesis, the text after (6.63) uses it (P(2n−3) = P(2n−2) = ∅), and the maps (6.60)–(6.63) act only on |∅,P,Q⟩; without it F_1(F̃T_B|b⟩) for pn(D) > 0 has no component the maps can produce
--   - encoding: P_n(d) ⊇ P_{n−1}(d) with P_{≤2n−4} → stated for P_{n+2}(d) ⊇ P_{n+1}(d), n ≥ 0; reason: the truncation P_{≤2n−4} exists only for n ≥ 2
--   - reading: F̃_k|∅,P,Q⟩ → F̃_k = 0 on the states with σ ≠ ∅; reason: explicit absolute constant in place of the O-notation
--   - encoding: F̃T_A|d^{…}D p_n⟩ etc. → the scaled basis element of the product diagram; reason: the displayed scale factors are those of (4.10) for the products (no loops are removed)
--   - reading: O(poly(|A|)·x) → C·|A|^k·x with absolute C, k quantified before n, r, s, d, ε; reason: explicit constants, uniform over the families as the paper's O(·) is
--   - reading: δ = d^{−1/2}|A| with d ≫ poly(|A|) (pp. 29, 68) → hypothesis d^{−1/2}|A| ≤ 1/2; reason: the regime the proofs need (Lemma A.4 needs ε < 1); the paper's O-bounds are asymptotic in it
--   - reading: `the isometry F(...)` defined on Fourier states of basis elements → the linear map on the span of these states given by the displayed values, error measured on that span as ‖F̃v − Fv‖₂ ≤ η‖v‖₂ for every linear combination v; reason: F is defined only on these states and is not asserted to be an isometry
--   - encoding: the members of a chain on their own columns → all members inside n columns, missing columns being vertical strands; pn(D) = 0 in B_k ↔ pn = (number of strands) in n columns; reason: an isomorphic copy; scales and Fourier norms agree (n − cc(D) is unchanged by adding strands)
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 6.9, p. 46

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Lemma 6.9 (arXiv:2605.05337v2, pp. 46–47; corrected: the hypothesis `pn(D) = 0` of its
restatement Lemma F.3, p. 71). There are absolute constants `C, k` such that for
`B = P_{n-1}(d) ⊆ A = P_n(d)` (written with `n + 2` in place of `n`, so that `P_{≤ 2n-4}` exists;
paper's basis along the chain (5.23); `d` in the semisimple range; regime `δ = d^{-1/2} |A| ≤ 1/2`)
and the basis elements `b = d^{(n-1-cc(D))/2} D ∈ B(B)` with `pn(D) = 0` (inside `P_n(d)`, `D` has the
strand of column `n` and propagating number `1`), each of the maps
`F_1(F̃T_B|b⟩) = F̃T_A|d^{(n-2-cc(D))/2} D p_n⟩` (6.56),
`F_2(F̃T_B|b⟩) = F̃T_A|d^{(n-1-cc(D))/2} b_{n-1} D p_n⟩` (6.57),
`F_3(F̃T_B|b⟩) = F̃T_A|d^{(n-1-cc(D))/2} D p_n b_{n-1}⟩` (6.58),
`F_4(F̃T_B|b⟩) = F̃T_A|d^{(n-cc(D))/2} b_{n-1} D p_n b_{n-1}⟩` (6.59)
(the right-hand sides are the scaled basis elements of the product diagrams), extended linearly,
is implemented up to operator norm error `C |A|^k δ` by the corresponding map
`F̃_1, …, F̃_4` of (6.60)–(6.63):
`|∅, P, Q⟩ ↦ |∅, P_{≤2n-4}∘α, Q_{≤2n-4}∘β⟩`, with `α, β ∈ {∅∘∅∘∅∘∅, ∅∘□∘∅∘∅}` as listed there
(row pattern, column pattern) = (∅∅∅∅, ∅∅∅∅), (∅□∅∅, ∅∅∅∅), (∅∅∅∅, ∅□∅∅), (∅□∅∅, ∅□∅∅). -/
theorem lemma_6_9 :
    ∃ (C : ℝ) (k : ℕ), ∀ (n d : ℕ), 2 * (n + 2) < d + 2 →
      (Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
      ∀ G : ChainGT (2 * n + 4) (partitionLevel (n + 2)) d (partitionBratteli (n + 2)),
        IsPaperBasisPartition G →
      (∀ (f : {D : partitionLevel (n + 2) (2 * n + 2) // pn D.1 = 1} → partitionLevel (n + 2) (2 * n + 4)),
        (∀ D, (f D).1 = comp D.1.1 (pointGen (n + 2) (n + 2))) →
      ∀ c : {D : partitionLevel (n + 2) (2 * n + 2) // pn D.1 = 1} → ℂ,
        vnorm (extendPattern (G.F (2 * n + 4) le_rfl) (G.F (2 * n + 2) (by omega)) Shape.size
              (2 * n) (by omega) (by omega) (fun _ => 0) (fun _ => 0) *ᵥ
            combo ((G.F (2 * n + 2) (by omega)).FTtilde (diagBasis (partitionLevel (n + 2) (2 * n + 2)) d))
              c (fun D => D.1) -
          combo ((G.F (2 * n + 4) le_rfl).FTtilde (diagBasis (partitionLevel (n + 2) (2 * n + 4)) d)) c f) ≤
        C * (Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) ^ k *
          ((Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) / Real.sqrt d) *
          vnorm (combo ((G.F (2 * n + 2) (by omega)).FTtilde
            (diagBasis (partitionLevel (n + 2) (2 * n + 2)) d)) c (fun D => D.1))) ∧
      (∀ (f : {D : partitionLevel (n + 2) (2 * n + 2) // pn D.1 = 1} → partitionLevel (n + 2) (2 * n + 4)),
        (∀ D, (f D).1 = comp (bridgeGen (n + 2) (n + 1)) (comp D.1.1 (pointGen (n + 2) (n + 2)))) →
      ∀ c : {D : partitionLevel (n + 2) (2 * n + 2) // pn D.1 = 1} → ℂ,
        vnorm (extendPattern (G.F (2 * n + 4) le_rfl) (G.F (2 * n + 2) (by omega)) Shape.size
              (2 * n) (by omega) (by omega) (fun j => if j = 2 then 1 else 0) (fun _ => 0) *ᵥ
            combo ((G.F (2 * n + 2) (by omega)).FTtilde (diagBasis (partitionLevel (n + 2) (2 * n + 2)) d))
              c (fun D => D.1) -
          combo ((G.F (2 * n + 4) le_rfl).FTtilde (diagBasis (partitionLevel (n + 2) (2 * n + 4)) d)) c f) ≤
        C * (Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) ^ k *
          ((Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) / Real.sqrt d) *
          vnorm (combo ((G.F (2 * n + 2) (by omega)).FTtilde
            (diagBasis (partitionLevel (n + 2) (2 * n + 2)) d)) c (fun D => D.1))) ∧
      (∀ (f : {D : partitionLevel (n + 2) (2 * n + 2) // pn D.1 = 1} → partitionLevel (n + 2) (2 * n + 4)),
        (∀ D, (f D).1 = comp (comp D.1.1 (pointGen (n + 2) (n + 2))) (bridgeGen (n + 2) (n + 1))) →
      ∀ c : {D : partitionLevel (n + 2) (2 * n + 2) // pn D.1 = 1} → ℂ,
        vnorm (extendPattern (G.F (2 * n + 4) le_rfl) (G.F (2 * n + 2) (by omega)) Shape.size
              (2 * n) (by omega) (by omega) (fun _ => 0) (fun j => if j = 2 then 1 else 0) *ᵥ
            combo ((G.F (2 * n + 2) (by omega)).FTtilde (diagBasis (partitionLevel (n + 2) (2 * n + 2)) d))
              c (fun D => D.1) -
          combo ((G.F (2 * n + 4) le_rfl).FTtilde (diagBasis (partitionLevel (n + 2) (2 * n + 4)) d)) c f) ≤
        C * (Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) ^ k *
          ((Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) / Real.sqrt d) *
          vnorm (combo ((G.F (2 * n + 2) (by omega)).FTtilde
            (diagBasis (partitionLevel (n + 2) (2 * n + 2)) d)) c (fun D => D.1))) ∧
      (∀ (f : {D : partitionLevel (n + 2) (2 * n + 2) // pn D.1 = 1} → partitionLevel (n + 2) (2 * n + 4)),
        (∀ D, (f D).1 = comp (bridgeGen (n + 2) (n + 1)) (comp (comp D.1.1 (pointGen (n + 2) (n + 2))) (bridgeGen (n + 2) (n + 1)))) →
      ∀ c : {D : partitionLevel (n + 2) (2 * n + 2) // pn D.1 = 1} → ℂ,
        vnorm (extendPattern (G.F (2 * n + 4) le_rfl) (G.F (2 * n + 2) (by omega)) Shape.size
              (2 * n) (by omega) (by omega) (fun j => if j = 2 then 1 else 0) (fun j => if j = 2 then 1 else 0) *ᵥ
            combo ((G.F (2 * n + 2) (by omega)).FTtilde (diagBasis (partitionLevel (n + 2) (2 * n + 2)) d))
              c (fun D => D.1) -
          combo ((G.F (2 * n + 4) le_rfl).FTtilde (diagBasis (partitionLevel (n + 2) (2 * n + 4)) d)) c f) ≤
        C * (Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) ^ k *
          ((Nat.card (partitionLevel (n + 2) (2 * n + 4)) : ℝ) / Real.sqrt d) *
          vnorm (combo ((G.F (2 * n + 2) (by omega)).FTtilde
            (diagBasis (partitionLevel (n + 2) (2 * n + 2)) d)) c (fun D => D.1))) := by sorry

end FoxmanQFT
