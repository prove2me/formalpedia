-- Prove2me | Theorems.hex_f5.hex_70.Thm_WangWildeExactCost_eb_ranges_zero_cost
-- name    : WangWildeExactCost.eb_ranges_zero_cost
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:48.701891+00:00
-- url     : https://prove2.me/theorems/f570b098-b33b-5bc1-8844-c7c71cad92ca
-- title:
--   Sec. VI.B — thermal, amplifier, additive-noise channels in their entanglement-breaking ranges are PPT binding with zero exact cost
-- statement:
--   The thermal channel $L_{\eta,N_B}$ with $\eta\in(0,1)$, $N_B\ge0$ and $(1-\eta)N_B\ge\eta$, the amplifier channel $A_{G,N_B}$ with $G>1$, $N_B\ge0$ and $(G-1)N_B\ge1$, and the additive-noise channel $T_\xi$ with $\xi\ge1$ are entanglement-breaking [Hol08], hence PPT entanglement binding, and (Proposition 13, Theorems 17, 19) have zero exact sequential and parallel entanglement cost.
--
--   Differences from the source:
--   - encoding: the channels L_{η,N_B}, A_{G,N_B}, T_ξ defined by the Heisenberg relations (240)-(242) with environment θ(N_B) (243) and Var x = Var p = ξ → any channel G on ℓ²(ℕ) (IsTraceClassChannel) whose action on characteristic functions χ_T(z) = Tr[T D(z)] is χ_T(√η z)e^{−(1−η)(N_B+1/2)|z|²}, χ_T(√G z)e^{−(G−1)(N_B+1/2)|z|²}, χ_T(z)e^{−ξ|z|²} respectively; reason: these are the characteristic-function forms of (240)-(242) (χ_θ(z) = e^{−(N_B+1/2)|z|²}; the noise (x+ip)/√2 with Var x = Var p = ξ multiplies χ by e^{−ξ|z|²}); the characteristic function determines a trace-class operator, so the predicate determines the channel, and it exists for the stated parameters
--   - encoding: entanglement-breaking → published BreaksTraceClassEntanglement (separable output for every input with every separable ancilla); reason: same notion on separable spaces
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
--   - encoding: E^(1)_PPT(N^{⊗n}) for the tensor-power channel N^{⊗n} → oneShotCostChoi (choiPow N n), the one-shot cost of the target Choi kernel (J^N)^{⊗n}; reason: Eq. (118) depends on N^{⊗n} only through N^{⊗n}(Γ_{R^nA^n}) = (J^N)^{⊗n} (Eqs. (115)-(116)); same value
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Sec. VI.B, entanglement-breaking ranges (p. 23), p. 23

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)
open QAlgorithms.Papers.Independent.Dependency50.P33 (BreaksTraceClassEntanglement)

namespace WangWildeExactCost

/-- **Sec. VI.B, entanglement-breaking ranges** (arXiv:1809.09592v2, p. 23). The thermal channel with
`(1−η)N_B ≥ η`, the amplifier channel with `(G−1)N_B ≥ 1` and the additive-noise channel with
`ξ ≥ 1` are entanglement-breaking, hence PPT entanglement binding, and have zero exact sequential
and parallel entanglement cost. -/
theorem eb_ranges_zero_cost :
    (∀ η NB : ℝ, 0 < η → η < 1 → 0 ≤ NB → η ≤ (1 - η) * NB →
      ∀ G : Op ℕ → Op ℕ, IsThermalChannel η NB G →
        BreaksTraceClassEntanglement G ∧ IsPPTBinding G ∧ seqCost G = 0 ∧ parCost G = 0) ∧
    (∀ g NB : ℝ, 1 < g → 0 ≤ NB → 1 ≤ (g - 1) * NB →
      ∀ G : Op ℕ → Op ℕ, IsAmplifierChannel g NB G →
        BreaksTraceClassEntanglement G ∧ IsPPTBinding G ∧ seqCost G = 0 ∧ parCost G = 0) ∧
    (∀ ξ : ℝ, 1 ≤ ξ →
      ∀ G : Op ℕ → Op ℕ, IsAdditiveNoiseChannel ξ G →
        BreaksTraceClassEntanglement G ∧ IsPPTBinding G ∧ seqCost G = 0 ∧
          parCost G = 0) := by sorry

end WangWildeExactCost
