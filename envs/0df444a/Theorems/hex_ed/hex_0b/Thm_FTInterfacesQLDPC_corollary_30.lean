-- Prove2me | Theorems.hex_ed.hex_0b.Thm_FTInterfacesQLDPC_corollary_30
-- name    : FTInterfacesQLDPC.corollary_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:43.928488+00:00
-- url     : https://prove2.me/theorems/ed0badd5-647e-50a7-bde3-20af036cb34d
-- title:
--   Corollary 30 — the interface $\Gamma_{r,1}$ on $h$ blocks (corrected: output index set)
-- statement:
--   Assume the standing assumptions of Section 4. There are a threshold $\delta_{\rm th}>0$ and constants $\mu,c,c'>0$ such that for every level $r\ge1$ there are $\lambda_r,\lambda'_r>0$ and a circuit $\Gamma_{r,1}$ as in Lemma 27 ($n_r$ qubits in, $m_r$ bare qubits out, qubit count and depth depending only on $r$) with the following property. For every $h\ge1$, reference $R$ and channel $\mathcal N$ on $h$ blocks of $C_r$ and $R$ with $|\mathcal N|_{\rm red}\le\mu n_r$ on each block, every $0<\delta<\delta_{\rm th}$ and every choice of the fault channels of the copies $\Gamma^i_{r,1}$, there is $\tau_r\in[0,1]$ with $\tau_r\le\lambda_r(c\delta)^{c'm_r}$ such that
--   $$\Big(\big(\textstyle\bigotimes_i\tilde{\mathcal T}_{\Gamma^i_{r,1}}\big)\otimes\mathcal I[R]\Big)\circ\mathcal N\circ\Big(\big(\textstyle\bigotimes_i\mathcal E^i_r\big)\otimes\mathcal I[R]\Big)=\sum_{F\subseteq[h]}(1-\tau_r)^{h-|F|}\tau_r^{|F|}\Big(\big(\textstyle\bigotimes_{i\notin F}\mathcal I\big)\otimes\big(\textstyle\bigotimes_{i\in F}\mathcal Z^i_{r\to1}\big)\Big)\circ\mathcal V_F\circ\Big(\big(\textstyle\bigotimes_{i\notin F}\mathcal I_{m_r}\big)\otimes\big(\textstyle\bigotimes_{i\in F}\mathcal E^i_r\big)\otimes\mathcal I[R]\Big)$$
--   (eq. (72)), where $\mathcal V_F$ is local stochastic with parameter $\delta'=\lambda'_r\delta$ with respect to the joint system of the bare output qubits of the blocks $i\notin F$ (the blocks in $F$ and $R$ forming the reference), and the $\mathcal Z^i_{r\to1}$ are channels from $n_r$ to $m_r$ qubits.
--
--   This is the multi-block form of the final decoding stage used in Theorem 25.
--
--   Differences from the source:
--   - encoding: r = O(1): qubit count, depth, λ_r and λ'_r depending only on r → δ_th, μ, c, c' uniform; for every r ≥ 1 there are λ_r, λ'_r and bounds x_r, d_r on the qubit count and depth, chosen before the reference, the gauge state, N and δ; reason: the statement is used for one fixed r in Theorem 25; 'depending only on r' means uniform in everything else
--   - reading: the interface circuit Γ_{r,1} from Lemma 27 → one circuit Γ_{r,1} with Lemma 27's bounds x_r, d_r, chosen before h, the reference, N and δ, used for every block; reason: the corollary applies the same circuit to all h blocks
--   - correction: indices (i, j), j ∈ [2^{r−r'}], and identities I^{i,j}_{m_r} → the bare output qubits (i, j), j ∈ [m_r], of the blocks i ∉ F; reason: notation: here r' = 1, each output 'block' is one bare qubit and 2^{r−1} = m_r by eq. (45); the printed index set mixes the two readings
--   - reading: V_F and Z^i_{r→1} for the subsets F → for each F ⊆ [h] its own V_F and channels Z^i (i ∈ F); one τ_r for all F; reason: eq. (72) uses one τ_r in the binomial weights and the remaining objects per F
--   - reading: E_r^{⊗h} with the gauge state η suppressed (eq. (49), arbitrary η) → a gauge state η_i for every block, the statement holds for all of them (quantified after the circuit wherever the statement has one); reason: eq. (49) leaves η arbitrary and the paper drops it from the notation; the proofs compose blocks encoded with different gauge states
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - reading: a finite gate set A with idle, computational-basis initialization and measurement, a universal unitary set (e.g. CNOT, H, T) and classically controlled versions → A = {idle (quantum or classical wire), |0⟩-preparation, Z-measurement, CNOT, H, T, classically controlled CNOT, H, T}; classical processing is built from these gates and is noisy like every location; reason: the paper names CNOT, H, T as its example and does not specify a noiseless classical co-processor (Defs. 10-11 make every location noisy)
--   - generalization: an efficient (polynomial-time) classical decoder → decoders computed by Boolean circuits over {AND, XOR, NOT, 1} of size at most A n_r^k + A; reason: a polynomial-time decoder has polynomial-size circuits, so the Lean hypothesis is implied by the paper's and the statement covers more; the construction only needs the decoding as a poly-size circuit
--   - reading: the decoder outputs a valid correction (residual equivalent to the identity) → the residual error commutes with the checks and acts trivially on the protected logical qubits (a stabilizer times a gauge operator); reason: Section 3.1 uses the subsystem code C_r with distance (46), so only the protected logical qubits must be restored
--   - reading: d_min^{(r)}, the minimum distance of the subsystem code → every Pauli commuting with the checks and acting non-trivially on the protected logical qubits has weight ≥ β n_r (dressed distance); reason: the paper does not define the subsystem distance beyond eq. (9); this is the standard notion and equals eq. (9) without gauge qubits
--   - encoding: a circuit with n-qubit input and m-qubit output → an IOCircuit: a circuit whose input and output wires are all quantum, with a labelling of them by the named qubit registers; reason: identifying the circuit's wires with the qubits of the blocks is part of specifying the circuit
--   - encoding: τ an error probability → 0 ≤ τ ≤ 1; reason: τ weighs a convex mixture of channels
--   - encoding: noise parameter δ < δ_th → 0 < δ < δ_th; reason: Def. 11 takes δ > 0
--   - encoding: a reference system R → any finite-dimensional R (a finite type indexing a basis); reason: all systems in the paper are finite-dimensional
-- source:
--   arXiv:2602.16948v2, Corollary 30, p. 32

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

namespace FTInterfacesQLDPC

/-- Corollary 30 (arXiv:2602.16948v2, p. 32), the interface `Γ_{r,1}` of Lemma 27 on `h` blocks.
Under the standing assumptions of Section 4 there are a threshold `δ_th > 0` and constants
`μ, c, c' > 0` such that for every level `r` there are `λ_r, λ'_r > 0` and a circuit `Γ_{r,1}`
(`n_r` qubits in, `m_r` bare qubits out, qubit count and depth depending only on `r`) such that
for every `h ≥ 1`, reference `R`, gauge states, channel `N` on `h` blocks of `C_r` with
`|N|_red ≤ μ n_r` on each block, `δ < δ_th` and every choice of the fault channels of the `h`
copies `Γ^i_{r,1}`, there is `τ_r ∈ [0,1]` with `τ_r ≤ λ_r (c δ)^{c' m_r}` such that
`((⊗_i T̃_{Γ^i_{r,1}}) ⊗ I[R]) ∘ N ∘ ((⊗_i E^i_r) ⊗ I[R]) = Σ_{F ⊆ [h]} (1-τ_r)^{h-|F|} τ_r^{|F|}
((⊗_{i ∉ F} I) ⊗ (⊗_{i ∈ F} Z^i_{r→1})) ∘ V_F ∘ ((⊗_{i ∉ F} I_{m_r}) ⊗ (⊗_{i ∈ F} E^i_r) ⊗ I[R])`
(eq. (72)), where `V_F` is local stochastic with parameter `λ'_r δ` with respect to the joint system
of the bare qubits of the blocks `i ∉ F`, and `Z^i_{r→1}` are channels from `n_r` to `m_r`
qubits. -/
theorem corollary_30 (S : Setting) (hS : S.Holds) :
    ∃ δth μ c c' : ℝ, 0 < δth ∧ 0 < μ ∧ 0 < c ∧ 0 < c' ∧
      ∀ r : ℕ, 1 ≤ r → ∃ (lam lam' : ℝ) (xr dr : ℕ), 0 < lam ∧ 0 < lam' ∧
      ∃ Γ : IOCircuit (Fin (S.fam.n r)) (Fin (S.fam.m r)),
        Γ.circ.qubitCount ≤ xr ∧ Γ.circ.d ≤ dr ∧
      ∀ h : ℕ, 1 ≤ h → ∀ (R : Type) [Fintype R] [DecidableEq R]
        (η : GaugeStates (S.fam.code r) (Fin h))
        (N : Chan (Qb (Fin h × Fin (S.fam.n r)) × R) (Qb (Fin h × Fin (S.fam.n r)) × R)),
        η.Valid → IsChannel N → UnifRedWeightLE (S.fam.code r) (μ * S.fam.n r) N →
      ∀ δ : ℝ, 0 < δ → δ < δth → ∀ Z : Fin h → Γ.circ.Faults, (∀ i, Γ.circ.ValidFaults (Z i)) →
      ∃ (τ : ℝ)
        (V : (F : Finset (Fin h)) →
          Chan (Qb ({i // ¬ i ∈ F} × Fin (S.fam.m r)) × (Qb ({i // i ∈ F} × Fin (S.fam.n r)) × R))
            (Qb ({i // ¬ i ∈ F} × Fin (S.fam.m r)) × (Qb ({i // i ∈ F} × Fin (S.fam.n r)) × R)))
        (Zc : (F : Finset (Fin h)) → {i // i ∈ F} →
          Chan (Qb (Fin (S.fam.n r))) (Qb (Fin (S.fam.m r)))),
        0 ≤ τ ∧ τ ≤ 1 ∧ τ ≤ lam * (c * δ) ^ (c' * S.fam.m r) ∧
        (∀ F, IsLocalStochastic1 (lam' * δ) (V F) ∧ ∀ i, IsChannel (Zc F i)) ∧
        withRef R (blocksChan fun i => Γ.io.noisy δ (Z i)) ∘ N ∘
            withRef R (encBlocks (S.fam.code r) η) =
          fun ρ => ∑ F : Finset (Fin h),
            (((1 - τ) ^ (h - F.card) * τ ^ F.card : ℝ) : ℂ) •
              (relabel R (splitBlocks (I := Fin (S.fam.m r)) (· ∈ F)).symm ∘
                withRef R (sumChan (blocksChan (Zc F)) id) ∘
                reindexChan (sumRefEquivR _ _ R).symm ∘ V F ∘ reindexChan (sumRefEquivR _ _ R) ∘
                withRef R (sumChan (encBlocks (S.fam.code r) fun i : {i // i ∈ F} => η i.1) id) ∘
                relabel R (splitBlocks (I := Fin (S.fam.m r)) (· ∈ F))) ρ := by sorry

end FTInterfacesQLDPC
