-- Prove2me | Theorems.hex_e8.hex_cc.Thm_LocalDecodersFT_theorem_6_1
-- name    : LocalDecodersFT.theorem_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:50.841678+00:00
-- url     : https://prove2.me/theorems/e8cc4e02-c7e8-5373-9c54-86b3e52bf07c
-- title:
--   Theorem 6.1 — stretched-exponential lifetime of the translation-invariant streaming decoders
-- statement:
--   There exist constants $p^*,c,c_r,C',\alpha>0$, a positive integer $t_0$, sparsity parameters $(\beta,\gamma,n)$ satisfying (2.2) and positive integers $q,q_s$ such that the following holds.
--
--   The four streaming decoders are: the repetition code on the ring $\mathbb Z_L$; the repetition code with open boundaries; the toric code on the $L\times L$ torus; and the surface code (the open-boundary toric decoder). All use clock period $q$, splitting period $q_s$ for the open-boundary versions, and timers $t_k=t_0n^k$. Let $L$ be any system size and $K\ge k_L$ any number of slices. Let the data-qubit and stabilizer-measurement faults over spacetime have any $p$-bounded law with $0<p<p^*/2$. Start from the all-0 state, run one of the four decoders for $T$ syndrome-extraction rounds, perform transversal readout, and run $\lceil c_rL\rceil$ cleanout steps. Then for every $T\ge1$
--   $$\mathbb P[\text{logical failure by time }T]\le T\,C'\exp(-cL^\alpha).$$
--   The constants do not depend on the decoder, $L$, $p$, the noise law, $K$ or $T$.
--
--   With $K=\Theta(\log L)$ slices, each of these local, translation-invariant decoders therefore protects a stored logical value for a stretched-exponential time.
--
--   Differences from the source:
--   - reading: k_L: the smallest k such that a single-cluster history of initial diameter w_k can expand to support a logical operator or prevent termination → the smallest k such that some single-cluster history of diameter ≤ w_k, run alone with k+1 slices (slice k the back wall) and read out, still holds a defect after cleanout or has an activity region whose spatial projection contains the support of a non-trivial X-logical; reason: the paper's definition is informal (p. 58); this is the reading the proof of Theorem 6.1 uses (single-cluster runs with slice k as back wall)
--   - encoding: p-bounded Pauli noise on data qubits → p-bounded bit-flip (X) faults on data qubits; reason: only the X part of the noise affects Z readout, and the X part of p-bounded Pauli noise is p-bounded
--   - reading: logical failure: defects remain after cleanout, or correction and accumulated error differ by a non-trivial logical operator → defects remain after ⌈c_r L⌉ cleanout steps, or correction + E_T is not an X-type stabilizer; reason: with no defects left the residual has trivial syndrome, so not being a stabilizer means being a non-trivial logical
--   - reading: the four decoders on systems of linear size L (open chain and surface patch not drawn) → the ring ℤ_L, the chain of L qubits with checks at 1, …, L−1, the L × L torus, and the unrotated L × L surface patch condensing at ±x; reason: the geometries of Sections 4.3, 5.3 and footnote 11; toric messages grow at c ∈ {0,1} and defects move at c = 0 as printed for Section 6.2
--   - encoding: constants t₀ > 0 (timers t_k = t₀ n^k are integers) → t₀ a positive integer; reason: the timers must be integers; t₀ is a constant positive integer (p. 48)
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 6.1, p. 59

import Mathlib
import Definitions.hex_6d.hex_1f.Def_LocalDecodersFT_Streaming

namespace LocalDecodersFT

/-- Theorem 6.1 (stretched-exponential lifetime; arXiv:2609.11457v2, p. 59). There exist constants
`p*, c, c_r, C', α > 0`, a positive integer `t₀`, sparsity parameters `(β, γ, n)` satisfying (2.2)
and positive integers `q, q_s` such that the following holds. Let `q` be the clock period of both
the repetition-code and toric-code streaming decoders and `q_s` the splitting period of their
open-boundary versions, with timers `t_k = t₀ n^k`. For every system size `L`, every `p`-bounded
law (`0 < p < p*/2`) of data-qubit bit flips and stabilizer-measurement faults over spacetime,
every number of slices `K ≥ k_L` and cleanout constant `c_r`: starting from the all-0 state,
running any one of the four streaming decoders (repetition code on the ring, repetition code with
open boundaries, toric code on the torus, surface code) for `T` syndrome-extraction rounds and
then performing transversal readout,
`P[logical failure by time T] ≤ T C' exp(−c L^α)` for every `T ≥ 1`. -/
theorem theorem_6_1 :
    ∃ (pstar c cr C' α : ℝ) (t0 : ℕ) (β γ : ℝ) (n q qs : ℕ),
      0 < pstar ∧ 0 < c ∧ 0 < cr ∧ 0 < C' ∧ 0 < α ∧ 0 < t0 ∧ SparsityParams β γ n ∧
      0 < q ∧ 0 < qs ∧ LifetimeBound pstar c cr C' α t0 β n q qs := by sorry

end LocalDecodersFT
