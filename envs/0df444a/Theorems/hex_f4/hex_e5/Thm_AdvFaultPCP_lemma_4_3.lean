-- Prove2me | Theorems.hex_f4.hex_e5.Thm_AdvFaultPCP_lemma_4_3
-- name    : AdvFaultPCP.lemma_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:38.698458+00:00
-- url     : https://prove2.me/theorems/f4e54155-09b5-55e6-ba0c-474b5a6b9351
-- title:
--   Lemma 4.3: compiling a logical circuit on three [k]^u blocks into transversal structure (corrected: time C·max(T̄,1)·(u·max(1,log₂ k))²)
-- statement:
--   There is an absolute constant $C$ such that: for a prime power $q$, $u\ge4$, $k\ge1$, $B_{in},B_{out}\subseteq[3]$ and a circuit $\bar{\mathcal R}$ on the $3k^u$ dits $K_{[3]}=K_1\sqcup K_2\sqcup K_3$ ($K_b=[k]^u$) using time $\bar T$ and gate set $\mathcal G=\{\mathrm{Init},\mathrm{Term},X^*,CX^*,CCX^*\}$ with input dits $K_{B_{in}}$ and output dits $K_{B_{out}}$, there is, with $k'=8k$, a circuit $\bar{\mathcal R}'$ on $K'_{[3]}$ ($K'_b=[k']^u\supseteq[k]^u=K_b$) with input dits $K'_{B_{in}}$, output dits $K'_{B_{out}}$, gate set $\mathcal G$ and time $\bar T'\le C\max(\bar T,1)(u\max(1,\log_2k))^2$, such that $\bar{\mathcal R}'(x)=(\bar{\mathcal R}(x|_{K_{B_{in}}}),0^{K'_{B_{out}}\setminus K_{B_{out}}})$ for every $x$, and every timestep of $\bar{\mathcal R}'$ either consists of $X^*$ gates or of transversal applications of one gate $G\in\{\mathrm{Init},\mathrm{Term},CX^*,CCX^*\}$ to slices $K'_b|_{i\to j}$ for one direction $i$.
--
--   Differences from the source:
--   - correction: time T̄′ ≤ O(T̄ (u log k)^2) → T̄′ ≤ C · max(T̄, 1) · (u · max(1, log₂ k))²; reason: boundary: at k = 1 or T̄ = 0 the printed bound is 0, but R̄′_start and R̄′_end take time Θ(u) > 0 (pp. 39-40: they apply Init/Term to K′_b ∖ K_b, which is nonempty since k′ > k); the corrected bound equals the printed one up to the constant for T̄ ≥ 1, k ≥ 2; excluded: nothing, the printed form is false only in these degenerate cases
--   - reading: "some G ∈ {Init, Term, CX^*, CCX^*}" → one gate G (one parameter a) per timestep; reason: the illustration (p. 38) fixes G = CX^a for one a
--   - reading: u, k ∈ ℕ → k ≥ 1; reason: [k] = {1, …, k}; log k is undefined at k = 0
--   - encoding: R̄′(x) = (R̄(x|_{K_{B_in}}), 0) as functions on F_q^{K′_{B_in}} → equality of the output values on every full input state (masked to the input dits); reason: same functions
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - reading: R uses gate set G (each layer a direct product of gates of G) → UsesGateSet allows identity gates in addition to G; reason: p. 16: every dit is acted on in every timestep, idling dits by identity gates; the paper's circuits for {Init, Term, CX^*} (e.g. R_A, Definition 2.12) idle dits
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 4.3, p. 38

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_57.hex_fc.Def_AdvFaultPCP_Transversal

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 4.3 (logical circuit compilation; arXiv:2608.16860v1, p. 38). For a prime power `q`
and `u ≥ 4`, let `R̄` be a circuit on the `3k^u` dits `K_{[3]} = K_1 ⊔ K_2 ⊔ K_3`, `K_b = [k]^u`,
using time `T̄` and gate set `{Init, Term, X^*, CX^*, CCX^*}`, with input dits
`K_{B_in} = ⊔_{b∈B_in} K_b` and output dits `K_{B_out}`. With `k' = 8k` there is a circuit `R̄'` on
`K'_{[3]}`, `K'_b = [k']^u ⊇ [k]^u = K_b`, with input dits `K'_{B_in}`, output dits `K'_{B_out}`,
time `T̄' ≤ O(T̄ (u log k)^2)` and the same gate set, whose function maps every `x` to
`(R̄(x|_{K_{B_in}}), 0^{K'_{B_out} ∖ K_{B_out}})`, and every timestep of which either consists of
`X^*` gates or of transversal applications of one gate `G ∈ {Init, Term, CX^*, CCX^*}` to slices
`K'_b|_{i→j}` for one direction `i`. The `O(·)` is an absolute constant `C`; the bound is read as
`C · max(T̄, 1) · (u · max(1, log₂ k))²`. -/
theorem lemma_4_3 : ∃ Cc : ℝ, 0 < Cc ∧ ∀ (F : Type) [Field F] [Fintype F] (u k : ℕ), 4 ≤ u →
    1 ≤ k → ∀ (Bin Bout : Finset (Fin 3)) (Rb : Circuit F (Fin 3 × (Fin u → Fin k))),
    UsesGateSet Rb (stdGates F) →
    Rb.act 0 = Finset.univ.filter (fun p => p.1 ∈ Bin) →
    Rb.act Rb.T = Finset.univ.filter (fun p => p.1 ∈ Bout) →
    ∃ Rp : Circuit F (Fin 3 × (Fin u → Fin (8 * k))),
      Rp.act 0 = Finset.univ.filter (fun p => p.1 ∈ Bin) ∧
      Rp.act Rp.T = Finset.univ.filter (fun p => p.1 ∈ Bout) ∧
      UsesGateSet Rp (stdGates F) ∧ HasTransversalStructure Rp ∧
      (Rp.T : ℝ) ≤ Cc * max (Rb.T : ℝ) 1 * ((u : ℝ) * max 1 (Real.logb 2 k)) ^ 2 ∧
      ∀ (x : Fin 3 × (Fin u → Fin (8 * k)) → F) (b : Fin 3) (κ' : Fin u → Fin (8 * k)), b ∈ Bout →
        Rp.run x Rp.T (b, κ') =
          if h : ∀ i, (κ' i : ℕ) < k then
            Rb.run (fun p => x (p.1, liftK p.2)) Rb.T (b, fun i => ⟨κ' i, h i⟩)
          else 0 := by sorry

end AdvFaultPCP
