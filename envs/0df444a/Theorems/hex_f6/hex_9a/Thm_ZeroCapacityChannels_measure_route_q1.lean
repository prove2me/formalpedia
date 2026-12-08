-- Prove2me | Theorems.hex_f6.hex_9a.Thm_ZeroCapacityChannels_measure_route_q1
-- name    : ZeroCapacityChannels.measure_route_q1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:35.091812+00:00
-- url     : https://prove2.me/theorems/f69a2369-8f17-557d-a213-19b16a67e147
-- title:
--   $Q^{(1)}$ of the measure-and-route channel — $Q^{(1)}(M)=0$ and $Q^{(1)}(M\otimes M)\ge Q^{(1)}(N_H\otimes A_e)$
-- statement:
--   Let $N_H:A_2\to B$ be a private Horodecki channel and $A_e$ the 50% erasure channel with the same input $A_2$. Let $M$ be the channel on $A_1A_2$ that measures the qubit $A_1$, applies $N_H$ (outcome $0$) or $A_e$ (outcome $1$) to $A_2$, and reveals the outcome. Then $Q^{(1)}(N_H)=Q^{(1)}(A_e)=0$, $Q^{(1)}(M)=0$, and
--   $$Q^{(1)}(M\otimes M)\ \ge\ Q^{(1)}(N_H\otimes A_e).$$
--
--   Differences from the source:
--   - generalization: 'let A_e be a 50%-erasure channel with the same input dimension for which Q(1)(N_H ⊗ A_e) > 0' → the hypothesis Q1(N_H ⊗ A_e) > 0 is dropped; reason: the four conclusion clauses hold without it; adding it back gives the page's chain Q(1)(M ⊗ M) ≥ Q(1)(N_H ⊗ A_e) > 0
--   - reading: 'This channel can be seen to have Q(1)(M) = 0 because Q(1)(N_H) = Q(1)(A_e) = 0' → the reasons Q1 N_H = 0 and Q1 A_e = 0 are stated as clauses as well; reason: they are claims of the sentence
--   - encoding: the measurement outcome revealed to the receiver → the block of the direct-sum output B ⊕ (A2 ⊕ |e⟩); reason: orthogonal blocks are a classical flag register
--   - encoding: the input A of N_H and the input C of A_e have the same dimension; 'identifying A ≃ C' → N_H and A_e = halfErasure a share the input index type a; reason: any two spaces of equal dimension are identified by a basis choice, as the page does
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
--   - encoding: a 50% erasure channel A_e with input C of dimension d → halfErasure C: Kraus operators (1/√2)Σ_x|x⟩⟨x| into C and (1/√2)|e⟩⟨j|, output Option C (none = erasure flag |e⟩); reason: the standard 50% erasure channel ρ ↦ ½ρ ⊕ ½Tr(ρ)|e⟩⟨e|; Ic does not depend on the Kraus representation
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Q(1) of the measure-and-route channel M (SOM p. 6)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
import Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
import Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
import Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki
import Definitions.hex_a2.hex_5c.Def_ZeroCapacityChannels_measureRoute

/-!
Smith, Yard, arXiv:0807.4935v2, SOM p. 6 (PDF 20): "Let `N_H` be a private Horodecki channel and
let `A_e` be a 50%-erasure channel with the same input dimension for which
`Q^(1)(N_H ⊗ A_e) > 0`. … This channel can be seen to have `Q^(1)(M) = 0` because
`Q^(1)(N_H) = Q^(1)(A_e) = 0`. However, the sender has control over which channel is applied to
which input, so `Q^(1)(M ⊗ M) ≥ Q^(1)(N_H ⊗ A_e) > 0`."
-/

namespace ZeroCapacityChannels

/-- **`Q^(1)` of the measure-and-route channel (SOM p. 6).** Let `N_H : A2 → B` be a private
Horodecki channel, `A_e` the 50% erasure channel on the same input `A2`, and `M` the channel on
`A1A2` that measures the qubit `A1` and applies `N_H` (outcome 0) or `A_e` (outcome 1) to `A2`,
revealing the outcome. Then `Q^(1)(N_H) = Q^(1)(A_e) = 0`, `Q^(1)(M) = 0` and
`Q^(1)(M ⊗ M) ≥ Q^(1)(N_H ⊗ A_e)`. -/
theorem measure_route_q1 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) (hN : IsPrivateHorodecki N) :
    Q1 N = 0 ∧ Q1 (halfErasure a) = 0 ∧ Q1 (measureRoute N (halfErasure a)) = 0 ∧
      Q1 (tensorChannel N (halfErasure a)) ≤
        Q1 (tensorChannel (measureRoute N (halfErasure a))
          (measureRoute N (halfErasure a))) := by sorry

end ZeroCapacityChannels
