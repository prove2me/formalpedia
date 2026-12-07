-- Prove2me | Theorems.hex_fe.hex_d1.Thm_LocalDecodersFT_theorem_6_6
-- name    : LocalDecodersFT.theorem_6_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:39.457975+00:00
-- url     : https://prove2.me/theorems/fed14e7a-8505-51eb-92c5-dc62cd5b1c05
-- title:
--   Theorem 6.6 — state preparation with a rising absorbing wall
-- statement:
--   There exist constants $p^*,c,c_r,C',\alpha>0$, a positive integer $t_0$, sparsity parameters $(\beta,\gamma,n)$ satisfying (2.2), positive integers $q,q_s$ and constants $M\ge1$, $c_w>0$ such that Theorem 6.1 holds with these constants and, in addition, the following holds.
--
--   Consider the periodic and open repetition- and toric-code decoders running the state-preparation procedure with rising-wall constant $M$ and $K=k_L$ slices, under $p$-bounded noise with $p<p^*/2$ and with cleanout constant $c_r$. Let $\mathcal B_{\mathrm{wall}}$ be the event that the diagnostic history contains a cluster of level at least $k_L$ that occurs before wall removal. For a diagnostic performed at any time $T\ge T_{\mathrm{prep}}$:
--   1. $\mathbb P[\mathcal B_{\mathrm{wall}}]\le C'\exp(-c_wL^\alpha)$;
--   2. on $\mathcal B_{\mathrm{wall}}^c$, the notions of Definitions 6.4-6.5 are well defined, and
--   $$\partial R_w=\psi_{\mathrm{true}}\oplus\psi(\cdot,T_{\mathrm{prep}});$$
--   3. $\mathbb P[\mathcal B_{\mathrm{wall}}^c\cap\mathrm{Fail}_{\mathrm{sp}}(T)]\le T\,C'\exp(-c_wL^\alpha)$.
--
--   Here $\partial$ is the $Z$-syndrome map, and $\psi_{\mathrm{true}}$ is the ideal first-round frame with the first-round faults removed. On $\mathcal B_{\mathrm{wall}}^c$ the decoder commits to a consistent initial frame, which differs from the true frame by $\partial R_w$.
--
--   Differences from the source:
--   - reading: "all notions in Definitions 6.4 and 6.5 are well-defined" → the wall-interacting clusters, E_C and F_C are defined from single-cluster runs, and the frame change of the full run equals the sum of the absorption patterns of the wall-interacting clusters; reason: the paper says the definitions are shown well defined during the proof (p. 64); the proof establishes this decoupling
--   - reading: "a defect sourced by C is absorbed", "correction-bit flips due to C" → absorptions and final corrections in the run of the procedure on C alone; reason: these are the single-cluster runs of the proof
--   - reading: times M·Σ t_j and the temporarily timed final slice → T_k = ⌊M Σ_{j<k} t_j⌋; while t + 1 < T_K the update runs with an auxiliary (K+1)-th slice that is always absorbing; reason: non-integer times are floored (p. 19); expiring final-slice defects are discarded by the auxiliary absorbing layer (p. 63-64)
--   - reading: ψ_true: the ideal initial frame with first-round faults removed → s̃₀ minus the syndrome pattern of the time-0 data faults and time-0 measurement faults (identically 0 in the diagnostic); reason: the definition on p. 67
--   - reading: k_L: the smallest k such that a single-cluster history of initial diameter w_k can expand to support a logical operator or prevent termination → the smallest k such that some single-cluster history of diameter ≤ w_k, run alone with k+1 slices (slice k the back wall) and read out, still holds a defect after cleanout or has an activity region whose spatial projection contains the support of a non-trivial X-logical; reason: the paper's definition is informal (p. 58); this is the reading the proof of Theorem 6.1 uses (single-cluster runs with slice k as back wall)
--   - reading: logical failure: defects remain after cleanout, or correction and accumulated error differ by a non-trivial logical operator → defects remain after ⌈c_r L⌉ cleanout steps, or correction + E_T is not an X-type stabilizer; reason: with no defects left the residual has trivial syndrome, so not being a stabilizer means being a non-trivial logical
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 6.6, p. 65

import Mathlib
import Definitions.hex_be.hex_08.Def_LocalDecodersFT_Wall

namespace LocalDecodersFT

/-- Theorem 6.6 (state preparation with a rising absorbing wall; arXiv:2609.11457v2, p. 65). There
exist constants `p*, c, c_r, C', α > 0`, a positive integer `t₀`, sparsity parameters `(β, γ, n)`
satisfying (2.2), positive integers `q, q_s` and constants `M ≥ 1`, `c_w > 0` such that both
Theorem 6.1 (`LifetimeBound`) and the following hold with these constants: for the periodic- and
open-boundary repetition- and toric-code decoders running the state-preparation procedure with
rising-wall constant `M`, `p`-bounded noise with `p < p*/2`, `K = k_L` and cleanout constant `c_r`,
and a diagnostic performed at any time `T ≥ T_prep`: `P[ℬ_wall] ≤ C' exp(−c_w L^α)`; on `ℬ_wall^c`
the notions of Definitions 6.4-6.5 are well defined and `∂R_w = ψ_true ⊕ ψ(·, T_prep)`; and
`P[ℬ_wall^c ∩ Fail_sp(T)] ≤ T C' exp(−c_w L^α)`. -/
theorem theorem_6_6 :
    ∃ (pstar c cr C' α : ℝ) (t0 : ℕ) (β γ : ℝ) (n q qs : ℕ) (M cw : ℝ),
      0 < pstar ∧ 0 < c ∧ 0 < cr ∧ 0 < C' ∧ 0 < α ∧ 0 < t0 ∧ SparsityParams β γ n ∧
      0 < q ∧ 0 < qs ∧ 1 ≤ M ∧ 0 < cw ∧
      LifetimeBound pstar c cr C' α t0 β n q qs ∧ PrepBound pstar cr C' α t0 β γ n q qs M cw := by sorry

end LocalDecodersFT
