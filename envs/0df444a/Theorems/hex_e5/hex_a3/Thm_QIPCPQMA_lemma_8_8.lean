-- Prove2me | Theorems.hex_e5.hex_a3.Thm_QIPCPQMA_lemma_8_8
-- name    : QIPCPQMA.lemma_8_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:21.09434+00:00
-- url     : https://prove2.me/theorems/e5a30310-650b-5d23-a344-509a2a451105
-- title:
--   Lemma 8.8 — rejection probability of the validity test (corrected: $\min\{\kappa\,\mathrm{dist}/M,1-\varepsilon\}$)
-- statement:
--   In the setting of Section 3 with $r=M/m$ blocks, let $I\subseteq[M]$ be block-aligned and let $|\varphi\rangle=\sum_{p,x,w}\alpha_{p,x,w}|p\rangle_{\mathsf P}|x\rangle_{\mathsf X}(S|w\rangle_{\mathsf W})$ be the state before the validity test of Definition 8.6, which runs the tester $L_W$. For each block let $r_i=w_i$ if the block lies in $I$ and $r_i=x_i$ otherwise. Then
--
--   $$\Pr[\text{verifier rejects in the validity test}]\ \ge\ \sum|\alpha_{p,x,w}|^2\cdot\min\Big\{\kappa\,\frac{\mathrm{dist}(r,C_W)}{M},\ 1-\varepsilon\Big\}.$$
--
--   The validity test forces the reported measurement record, glued with the unsent part of the witness, to stay close to the classical code $C_W$.
--
--   Differences from the source:
--   - correction: Pr[reject] ≥ κ·Σ|α_{p,x,w}|²·dist(r, C_W)/M → Pr[reject] ≥ Σ|α_{p,x,w}|²·min{κ·dist(r, C_W)/M, 1 − ε}; reason: the printed bound exceeds 1 when κ > M on a basis state with r ∉ C_W, since a probability is at most 1; the proof cites Lemma 2.3, whose tester gives exactly the min; both agree when κ·dist(r, C_W) ≤ (1 − ε)M
--   - correction: Fix W ∈ {X, W} → W ∈ {X, Z}; reason: typo
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - encoding: a block-aligned set I ⊆ [M]; the measurement in Definition 8.6 → the set of blocks contained in I (sel); Pr[reject] = Σ|α_{p,x,w}|²·Pr[L_W rejects r]; reason: a block-aligned set is determined by its blocks; the verifier measures W in basis W and reads X in the computational basis (Born rule)
--   - encoding: L_W, the tester of Lemma 2.3 for C_W with parameters ε, κ_W; κ = min(κ_X, κ_Z) → the row-sampling tester with N_W = ⌈(κ_W/ρ)·log(1/ε)/(1 − ε)⌉ samples of H_W; κ = min(κ_X, κ_Z) ≤ κ_W; reason: Notation 3.1
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 34, PDF 37, Lemma 8.8

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 8.8 (p. 34, PDF 37), corrected. In the setting of Section 3 with
`r = M/m` blocks, let `I` be block-aligned (`sel b` iff block `b ⊆ I`) and
`|φ⟩ = ∑_{p,x,w} α_{p,x,w} |p⟩_P|x⟩_X(S|w⟩_W)` the state before the validity test of
Definition 8.6, run with the tester `L_W` of Lemma 2.3. With `r_i = w_i` for blocks in `I` and
`r_i = x_i` otherwise,
`Pr[reject] ≥ ∑ |α_{p,x,w}|² · min{κ · dist(r, C_W)/M, 1 − ε}`
(the printed bound `κ ∑ |α|² dist(r, C_W)/M` exceeds `1` for large `κ`). -/
theorem lemma_8_8 (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] (m r : ℕ)
    (hm : 0 < m) (hM : C.M = r * m) (sel : ℕ → Bool) (α : P × F2Vec C.M × F2Vec C.M → ℂ)
    (hα : nsq α = 1) :
    ∑ pxw, ‖α pxw‖ ^ 2 *
        min (C.κ * (distCode (C.H W) (mixSel m sel pxw.2.1 pxw.2.2) : ℝ) / C.M) (1 - C.ε) ≤
      validityRej (C.H W) (C.N W) m sel α := by sorry

end QIPCPQMA
