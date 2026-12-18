-- Prove2me | Theorems.hex_e1.hex_a7.Thm_BPQMLDPC_trajectory_law
-- name    : BPQMLDPC.trajectory_law
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:38.360464+00:00
-- url     : https://prove2.me/theorems/e1a7ed04-c047-5438-913b-247b7736b535
-- title:
--   Trajectory law — conditioned on $i\in G_\ell$, the coefficient trajectory $a_{\ell,i}$ is uniform on $A_\ell$
-- statement:
--   Let $q$ be prime, $2\le d_v<d_c$, $N$, $\ell$, a variable node $i$ and a choice of outgoing edges. Over the regular ensemble, for every $a\in A_\ell$,
--   $$\mathbb P\{i\in G_\ell,\ a_{\ell,i}=a\}=\frac{\mathbb P\{i\in G_\ell\}}{|A_\ell|},$$
--   i.e. $\mathbb P\{a_{\ell,i}=a\mid i\in G_\ell\}=\mathbb P\{A_\ell=a\}$ with $A_\ell$ uniform on $A_\ell$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: random (d_v, d_c)-regular ensemble → uniform average over socket bijections `(Σ _ : Fin N, Fin d_v) ≃ (Σ _ : Fin (N d_v / d_c), Fin d_c)` and independent uniform unit coefficients per edge; reason: the socket construction of p. 19
--   - encoding: P{a_{ℓ,i} = a | i ∈ G_ℓ} = P{A_ℓ = a} → P{i ∈ G_ℓ ∧ (N_ℓ(i), a_{ℓ,i}) = (regular tree, a)} = P{i ∈ G_ℓ} / |A_ℓ|; reason: equivalent when P{i ∈ G_ℓ} > 0 (A_ℓ is uniform, p. 18); avoids dividing by zero; on G_ℓ the degree tree is always the regular one
--   - generalization: the decoder fixes one outgoing edge e_i per variable node and an (arbitrary) order of G_ℓ → the statement holds for every choice rule `out`, `ord` given as functions of the Tanner graph (socket matching), separately for each N; reason: the paper leaves both choices free ('fix one outgoing edge', 'an arbitrary ordering', pp. 20, 29); each fixed choice is an instance
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Section 6, p. 26

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder
import Definitions.hex_41.hex_90.Def_BPQMLDPC_Ensembles

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Section 6, p. 26 (law of the coefficient trajectory): in the regular
ensemble the event `i ∈ G_ℓ` depends only on the Tanner graph, and conditioned on it the normalized
coefficients of `N_ℓ(i)` are i.i.d. uniform on `[q] ∖ {0}`, so
`P{a_{ℓ,i} = a | i ∈ G_ℓ} = P{A_ℓ = a}` for every `a ∈ A_ℓ`; stated without division as
`P{i ∈ G_ℓ, (N_ℓ(i), a_{ℓ,i}) = (regular tree, a)} = P{i ∈ G_ℓ} / |A_ℓ|`. -/
theorem trajectory_law {q : ℕ} [NeZero q] (hq : q.Prime) {N dv dc : ℕ} (hdv : 2 ≤ dv)
    (hdc : dv < dc) (ℓ : ℕ) (i : Fin N) (out : RegSample N dv dc → Fin N → Fin dv)
    (a₀ : RegTraj q dv dc ℓ) :
    regProb (q := q) (fun σ a => i ∈ goodSet (regTanner σ) ℓ (out σ) ∧
        (⟨degTree (regTanner σ) ℓ ⟨i, out σ i⟩, trajOf (regTanner σ) a ℓ ⟨i, out σ i⟩⟩ :
          Σ D : DTree ℓ, TrajD q ℓ D) = ⟨constTree dv dc ℓ, a₀⟩) =
      regProb (q := q) (fun σ _ => i ∈ goodSet (regTanner σ) ℓ (out σ)) /
        (Fintype.card (RegTraj q dv dc ℓ) : ℝ) := by sorry

end BPQMLDPC
