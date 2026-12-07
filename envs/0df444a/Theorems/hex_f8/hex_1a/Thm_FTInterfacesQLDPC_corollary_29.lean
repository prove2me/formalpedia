-- Prove2me | Theorems.hex_f8.hex_1a.Thm_FTInterfacesQLDPC_corollary_29
-- name    : FTInterfacesQLDPC.corollary_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:32.418949+00:00
-- url     : https://prove2.me/theorems/f81a7158-1b12-530c-887c-d5f90b9a82d9
-- title:
--   Corollary 29 — the interface $\Gamma_{r,r'}$ on $h$ blocks
-- statement:
--   Assume the standing assumptions of Section 4. For every bound $D$ there are polynomials $p_1,p_2,p_3$, constants $\mu,\theta,\lambda,d,c,c'>0$ and $\delta_{\rm th}>0$ such that for $r>r'>1$ with $r-r'\le D$ there is a circuit $\Gamma_{r,r'}$ as in Lemma 26 ($n_r$ qubits in, $2^{r-r'}$ blocks of $n_{r'}$ qubits out, fewer than $\theta m_rp_1(m_r)$ qubits, depth below $d\,p_2(m_r)$) with the following property. For every $h\ge1$, reference $R$ and channel $\mathcal N$ on $h$ blocks of $C_r$ and $R$ with $|\mathcal N|_{\rm red}\le\mu n_r$ on each block, every $0<\delta<\delta_{\rm th}$ and every choice of the fault channels of the copies $\Gamma^i_{r,r'}$, there is $\tau_r\in[0,1]$ with $\tau_r\le\lambda p_3(m_{r'})(c\delta)^{c'm_{r'}}$ such that
--   $$\Big(\big(\textstyle\bigotimes_{i}\tilde{\mathcal T}_{\Gamma^i_{r,r'}}\big)\otimes\mathcal I[R]\Big)\circ\mathcal N\circ\Big(\big(\textstyle\bigotimes_i\mathcal E^i_r\big)\otimes\mathcal I[R]\Big)=\sum_{F\subseteq[h]}(1-\tau_r)^{h-|F|}\tau_r^{|F|}\Big(\big(\textstyle\bigotimes_{i\notin F}\mathcal I^i\big)\otimes\big(\textstyle\bigotimes_{i\in F}\mathcal Z^i_{r\to r'}\big)\Big)\circ\mathcal N'_F\circ\Big(\big(\textstyle\bigotimes_{i\notin F,\,j}\mathcal E^{i,j}_{r'}\big)\otimes\big(\textstyle\bigotimes_{i\in F}\mathcal E^i_r\big)\otimes\mathcal I[R]\Big)$$
--   (eq. (69)), where $\mathcal N'_F$ is a channel with reduced weight at most $\mu n_r$ on each remaining block of $C_r$ and at most $\mu n_{r'}$ on each block of $C_{r'}$, and the $\mathcal Z^i_{r\to r'}$ are channels from $n_r$ to $2^{r-r'}n_{r'}$ qubits.
--
--   Each block independently either succeeds or fails, which is the starting point of the error analysis across levels.
--
--   Differences from the source:
--   - encoding: r − r' = O(1) → for every bound D there are constants (depending on D) such that the claim holds for all r > r' > 1 with r − r' ≤ D; reason: the proof absorbs 2^{r−r'} + 1 and poly(m_r) = O(poly(m_{r'})) into the constants (p. 30, eqs. (66)-(67))
--   - reading: the interface circuit Γ_{r,r'} from Lemma 26 → one circuit Γ_{r,r'} with Lemma 26's qubit and depth bounds (polynomials p₁, p₂, constants θ, d), chosen before h, the reference, N and δ, used for every block; reason: the corollary applies the same circuit to all h blocks, whose effective noise channels differ
--   - reading: r > r' with r − r' = O(1) → r > r' > 1; reason: Γ_{r,r'} of Lemma 26 is defined for r' > 1
--   - reading: under circuit-level stochastic noise with parameter δ (no threshold written) → 0 < δ < δ_th; reason: δ_th is among the constants of the corollary and Lemma 26 requires δ < δ_th
--   - reading: N'_F and Z^i_{r→r'} for the subsets F → for each F ⊆ [h] its own N'_F, channels Z^i (i ∈ F) and output gauge states; one τ_r for all F; reason: eq. (69) uses one τ_r in the binomial weights and the remaining objects per F
--   - reading: E_r^{⊗h} with the gauge state η suppressed (eq. (49), arbitrary η) → a gauge state η_i for every block, the statement holds for all of them (quantified after the circuit wherever the statement has one); reason: eq. (49) leaves η arbitrary and the paper drops it from the notation; the proofs compose blocks encoded with different gauge states
--   - reading: output encodings E_{r'} with suppressed gauge state → some gauge states η' of the output blocks (existential, part of the right-hand side); reason: the right-hand side is produced by the interface, which prepares fresh gauge qubits of C_{r'} (p. 26); their state is not specified
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - reading: a finite gate set A with idle, computational-basis initialization and measurement, a universal unitary set (e.g. CNOT, H, T) and classically controlled versions → A = {idle (quantum or classical wire), |0⟩-preparation, Z-measurement, CNOT, H, T, classically controlled CNOT, H, T}; classical processing is built from these gates and is noisy like every location; reason: the paper names CNOT, H, T as its example and does not specify a noiseless classical co-processor (Defs. 10-11 make every location noisy)
--   - generalization: an efficient (polynomial-time) classical decoder → decoders computed by Boolean circuits over {AND, XOR, NOT, 1} of size at most A n_r^k + A; reason: a polynomial-time decoder has polynomial-size circuits, so the Lean hypothesis is implied by the paper's and the statement covers more; the construction only needs the decoding as a poly-size circuit
--   - reading: the decoder outputs a valid correction (residual equivalent to the identity) → the residual error commutes with the checks and acts trivially on the protected logical qubits (a stabilizer times a gauge operator); reason: Section 3.1 uses the subsystem code C_r with distance (46), so only the protected logical qubits must be restored
--   - reading: d_min^{(r)}, the minimum distance of the subsystem code → every Pauli commuting with the checks and acting non-trivially on the protected logical qubits has weight ≥ β n_r (dressed distance); reason: the paper does not define the subsystem distance beyond eq. (9); this is the standard notion and equals eq. (9) without gauge qubits
--   - encoding: m_r logical qubits teleported into 2^{r-r'} blocks of m_{r'} (B'_i consecutive, p. 25) → the binder hm : m_r = 2^{r-r'} m_{r'} and the consecutive split Fin m_r ≃ Fin 2^{r-r'} × Fin m_{r'}; reason: the equality follows from eq. (45); it is needed to name the split of the logical qubits
--   - encoding: a circuit with n-qubit input and m-qubit output → an IOCircuit: a circuit whose input and output wires are all quantum, with a labelling of them by the named qubit registers; reason: identifying the circuit's wires with the qubits of the blocks is part of specifying the circuit
--   - encoding: τ an error probability → 0 ≤ τ ≤ 1; reason: τ weighs a convex mixture of channels
--   - encoding: a reference system R → any finite-dimensional R (a finite type indexing a basis); reason: all systems in the paper are finite-dimensional
--   - encoding: (⊗_{i∈[h]∖F} I^i_r) → the identity on the output blocks of the i ∉ F; reason: notation: the identity acts on the 2^{r−r'} output blocks of block i
-- source:
--   arXiv:2602.16948v2, Corollary 29, p. 31

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

namespace FTInterfacesQLDPC

/-- Corollary 29 (arXiv:2602.16948v2, p. 31), the interface `Γ_{r,r'}` of Lemma 26 on `h` blocks.
Under the standing assumptions of Section 4, for every bound `D` on `r - r'` there are polynomials
`p₁, p₂, p₃`, constants `μ, θ, λ, d, c, c' > 0` and a threshold `δ_th > 0` such that for
`r > r' > 1`, `r - r' ≤ D`, there is a circuit `Γ_{r,r'}` (`n_r` qubits in, `2^{r-r'}` blocks of
`n_{r'}` qubits out, fewer than `θ m_r p₁(m_r)` qubits, depth below `d p₂(m_r)`) such that for
every `h ≥ 1`, reference `R`, gauge states, channel `N` on `h` blocks of `C_r` with
`|N|_red ≤ μ n_r` on each block, `δ < δ_th` and every choice of the fault channels of the `h`
copies `Γ^i_{r,r'}`, there is `τ_r ∈ [0,1]` with `τ_r ≤ λ p₃(m_{r'}) (c δ)^{c' m_{r'}}` such that
`((⊗_i T̃_{Γ^i}) ⊗ I[R]) ∘ N ∘ ((⊗_i E^i_r) ⊗ I[R]) = Σ_{F ⊆ [h]} (1-τ_r)^{h-|F|} τ_r^{|F|}
((⊗_{i ∉ F} I^i) ⊗ (⊗_{i ∈ F} Z^i_{r→r'})) ∘ N'_F ∘ ((⊗_{i ∉ F, j} E^{i,j}_{r'}) ⊗ (⊗_{i ∈ F} E^i_r) ⊗ I[R])`
(eq. (69)), where `N'_F` is a channel of reduced weight at most `μ n_r` on each block of `C_r` and
at most `μ n_{r'}` on each block of `C_{r'}`, and `Z^i_{r→r'}` are channels from `n_r` to
`2^{r-r'} n_{r'}` qubits. -/
theorem corollary_29 (S : Setting) (hS : S.Holds) :
    ∀ D : ℕ, ∃ (p₁ p₂ p₃ : Polynomial ℝ) (μ θ lam d c c' δth : ℝ),
      0 < μ ∧ 0 < θ ∧ 0 < lam ∧ 0 < d ∧ 0 < c ∧ 0 < c' ∧ 0 < δth ∧
      ∀ r r' : ℕ, 1 < r' → r' < r → r - r' ≤ D →
      ∀ (hm : S.fam.m r = 2 ^ (r - r') * S.fam.m r'),
      ∃ Γ : IOCircuit (Fin (S.fam.n r)) (Fin (2 ^ (r - r')) × Fin (S.fam.n r')),
        (Γ.circ.qubitCount : ℝ) < θ * S.fam.m r * p₁.eval (S.fam.m r : ℝ) ∧
        (Γ.circ.d : ℝ) < d * p₂.eval (S.fam.m r : ℝ) ∧
      ∀ h : ℕ, 1 ≤ h → ∀ (R : Type) [Fintype R] [DecidableEq R]
        (η : GaugeStates (S.fam.code r) (Fin h))
        (N : Chan (Qb (Fin h × Fin (S.fam.n r)) × R) (Qb (Fin h × Fin (S.fam.n r)) × R)),
        η.Valid → IsChannel N → UnifRedWeightLE (S.fam.code r) (μ * S.fam.n r) N →
      ∀ δ : ℝ, 0 < δ → δ < δth → ∀ Z : Fin h → Γ.circ.Faults, (∀ i, Γ.circ.ValidFaults (Z i)) →
      ∃ (τ : ℝ)
        (N' : (F : Finset (Fin h)) →
          Chan (Qb (({i // i ∈ F} × Fin (S.fam.n r)) ⊕
                ({i // ¬ i ∈ F} × Fin (2 ^ (r - r'))) × Fin (S.fam.n r')) × R)
            (Qb (({i // i ∈ F} × Fin (S.fam.n r)) ⊕
                ({i // ¬ i ∈ F} × Fin (2 ^ (r - r'))) × Fin (S.fam.n r')) × R))
        (Zc : (F : Finset (Fin h)) → {i // i ∈ F} →
          Chan (Qb (Fin (S.fam.n r))) (Qb (Fin (2 ^ (r - r')) × Fin (S.fam.n r'))))
        (η' : (F : Finset (Fin h)) →
          GaugeStates (S.fam.code r') ({i // ¬ i ∈ F} × Fin (2 ^ (r - r')))),
        0 ≤ τ ∧ τ ≤ 1 ∧
        τ ≤ lam * p₃.eval (S.fam.m r' : ℝ) * (c * δ) ^ (c' * S.fam.m r') ∧
        (∀ F, IsChannel (N' F) ∧
          SumRedWeightLE (S.fam.code r) (S.fam.code r') (μ * S.fam.n r) (μ * S.fam.n r') (N' F) ∧
          (∀ i, IsChannel (Zc F i)) ∧ (η' F).Valid) ∧
        withRef R (blocksChan fun i => Γ.io.noisy δ (Z i)) ∘ N ∘
            withRef R (encBlocks (S.fam.code r) η) =
          fun ρ => ∑ F : Finset (Fin h),
            (((1 - τ) ^ (h - F.card) * τ ^ F.card : ℝ) : ℂ) •
              (relabel R ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)).trans
                  (splitBlocks (I := Fin (2 ^ (r - r')) × Fin (S.fam.n r')) (· ∈ F)).symm) ∘
                withRef R (sumChan (blocksChan (Zc F)) id) ∘ N' F ∘
                withRef R (sumChan (encBlocks (S.fam.code r) fun i : {i // i ∈ F} => η i.1)
                  (encBlocks (S.fam.code r') (η' F))) ∘
                relabel R ((splitBlocks (I := Fin (S.fam.m r)) (· ∈ F)).trans
                  (Equiv.sumCongr (Equiv.refl _) (refineBlocks (levelSplit S.fam r r' hm))))) ρ := by sorry

end FTInterfacesQLDPC
