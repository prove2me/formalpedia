-- Prove2me | Theorems.hex_e8.hex_2e.Thm_WangWildeExactCost_covariant_channels
-- name    : WangWildeExactCost.covariant_channels
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:47.919529+00:00
-- url     : https://prove2.me/theorems/e82eaaef-0275-5671-b50f-ce96fb8cb2ca
-- title:
--   Sec. V — a covariant channel is resource-seizable with its Choi state, and $E_{\rm PPT}(N)=E_{\rm PPT}(N(\Phi_{A'A}))$
-- statement:
--   Let $N_{A\to B}$ be a finite-dimensional channel that is covariant: for a finite group $G$ with unitary representations $\{U^g_A\}$, $\{V^g_B\}$, $N\circ\mathcal U^g_A=\mathcal V^g_B\circ N$ for all $g$ (Eq. (224)) and $\frac1{|G|}\sum_g\mathcal U^g_A(X)=\operatorname{Tr}[X]\,I/|A|$. Then $N$ is PPT-simulable with associated resource state its Choi state $\omega_{A'B'}=N_{A\to B}(\Phi_{A'A})=J^N/|A|$, it is resource-seizable, and therefore (Theorem 21) its exact entanglement cost equals the exact entanglement cost of its Choi state: $E_{\rm PPT}(N)=E_{\rm PPT}(N(\Phi_{A'A}))$.
--
--   Differences from the source:
--   - encoding: finite-dimensional A, B; |A| ≥ 1 → Fintype A, B with [Nonempty A]; reason: a channel acts on states, which need dim ≥ 1
--   - encoding: 'PPT-simulable … and resource-seizable' → IsResourceSeizable N ω (whose definition includes IsPPTSimulable N ω); reason: Definition 5 presupposes Definition 4; no clause is lost
--   - reading: group G with unitary channel representations → a finite group G and group homomorphisms into the unitary groups of A and B; reason: (1/|G|) Σ_g presupposes G finite; 'representation' read as a homomorphism
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Sec. V, covariant channels (p. 21), p. 21

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Sec. V, covariant channels** (arXiv:1809.09592v2, p. 21). A covariant finite-dimensional channel
`N_{A→B}` (Eq. (224), with a completely depolarizing twirl) is PPT-simulable with resource state its
Choi state `ω_{A'B'} = N(Φ_{A'A}) = J^N/|A|` and resource-seizable, and its exact entanglement cost
equals that of its Choi state: `E_PPT(N) = E_PPT(J^N/|A|)`. -/
theorem covariant_channels {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (N : Op A → Op B)
    (hN : IsTraceClassChannel N) (hcov : IsCovariant N) :
    IsResourceSeizable N (((Fintype.card A : ℂ))⁻¹ • choi N) ∧
      seqCost N = stateCost (((Fintype.card A : ℂ))⁻¹ • choi N) := by sorry

end WangWildeExactCost
