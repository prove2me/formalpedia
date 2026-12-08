-- Prove2me | Theorems.hex_f9.hex_63.Thm_QMarkovRobust_proposition_1
-- name    : QMarkovRobust.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:28.12932+00:00
-- url     : https://prove2.me/theorems/f9638e18-a555-56c7-84e2-58ff961ba772
-- title:
--   Proposition 1 — the optimal Markov state $\omega[\delta,\tau]$ for a fixed decomposition and formula (28)
-- statement:
--   Let $\rho_{ABC}$ be a state. Fix a decomposition $B\hookrightarrow\hat B=\bigoplus_{j<k}b^L_j\otimes b^R_j$ ($\dim b^L_j=l_j$, $\dim b^R_j=r_j$), given by an isometry $W$ (the direct sum $\delta$ followed by the tensor embeddings $\tau_j$). Put $\hat\rho=(1_A\otimes W\otimes1_C)\rho(1_A\otimes W\otimes1_C)^\dagger$, and form $q_j$, $\omega^{(j)}$, $\sigma^{(j)}$, $\chi^{(j)}$ and $\omega[\delta,\tau]=\bigoplus_jq_j\sigma^{(j)}\otimes\chi^{(j)}$ as in (26)-(27). Then:
--
--   1. Eq. (28) holds: $D(\hat\rho\|\omega[\delta,\tau])=-S(\rho)+H(q)+\sum_{j:q_j\ne0}q_j\big(S(\sigma^{(j)})+S(\chi^{(j)})\big)$.
--   2. Among the Markov states $\bigoplus_jp_j\mu^{(j)}_{Ab^L_j}\otimes\mu^{(j)}_{b^R_jC}$ with this decomposition, $\omega[\delta,\tau]$ has the smallest relative entropy to $\hat\rho$. Here $p$ is any probability vector, and $\mu^{(j)}$ are states whenever $p_j>0$.
--
--   Entropies are in bits.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: D(ρ‖σ) = Tr ρ(log ρ − log σ), +∞ when supp ρ ⊄ supp σ (p. 2) → relEnt ρ σ : EReal, equal to ⊤ unless ker σ ⊆ ker ρ, otherwise Re Tr ρ(log₂ ρ − log₂ σ); reason: EReal represents +∞; ker σ ⊆ ker ρ is supp ρ ⊆ supp σ for Hermitian operators
--   - encoding: a direct sum decomposition δ : B ↪ B̂ = ⊕_j B_j with tensor embeddings τ_j : B_j ↪ b^L_j ⊗ b^R_j (p. 5) → one isometry W : B → BHat l r = Σ j : Fin k, Fin (l j) × Fin (r j); the block projection P_j keeps the coordinates with first component j; reason: δ and τ enter only through the composite (⊕_j τ_j)∘δ, which is such an isometry, and every such W arises (δ = W, τ_j = id); the paper notes the τ_j may be taken unitary (p. 5)
--   - encoding: ρ regarded on A B̂ C with 1_AC ⊗ P_j (Proposition 1, p. 6) → ρ̂ = embed 1 W 1 ρ = (1_A ⊗ W ⊗ 1_C) ρ (1_A ⊗ W ⊗ 1_C)†; reason: the paper's ρ on A B̂ C; A and C are not enlarged in Proposition 1
--   - reading: Σ_j over all blocks, ω^(j) = (1⊗P_j)ρ(1⊗P_j)/q_j (Eq. (26)), undefined when q_j = 0 → sums run over the blocks with q_j ≠ 0; blockState is the zero operator when q_j = 0; reason: a block of zero weight carries no state and contributes nothing to (26)-(28), (36), (58)
--   - reading: S(ρ) in (28), with ρ 'understood to be also a state on Â B̂ Ĉ' (p. 5) → vnEntropy ρ of the original state; reason: the isometric embedding does not change the entropy
--   - reading: 'among all Markov states with decomposition (23) of B̂' → the block states blockMarkov p μL μR (Eq. (30)) for this decomposition: p a probability vector, μL j and μR j states whenever p j > 0; reason: these are the Markov states the proof (29)-(35) ranges over; a block with p_j = 0 carries no state
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Proposition 1, p. 6

import Mathlib
import Definitions.hex_46.hex_d8.Def_QMarkovRobust_Blocks
import Definitions.hex_40.hex_4b.Def_QMarkovRobust_Classical

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Proposition 1 (PDF p. 6). Let `ρ` be a
state of `ABC` and fix a decomposition `B ↪ B̂ = ⊕_{j<k} b^L_j ⊗ b^R_j` (`dim b^L_j = l j`,
`dim b^R_j = r j`), given by an isometry `W : B → B̂` (the direct sum `δ` followed by the tensor
embeddings `τ_j`). With `ρ̂ = (1 ⊗ W ⊗ 1) ρ (1 ⊗ W ⊗ 1)†`, `q_j`, `σ^(j)`, `χ^(j)` and
`ω[δ,τ] = ⊕_j q_j σ^(j) ⊗ χ^(j)` as in Eqs. (26)-(27):
(28) `D(ρ̂‖ω[δ,τ]) = −S(ρ) + H(q) + Σ_{j : q_j ≠ 0} q_j (S(σ^(j)) + S(χ^(j)))`, and
`ω[δ,τ]` has the smallest relative entropy to `ρ̂` among all Markov states
`⊕_j p_j µ^(j)_{A b^L_j} ⊗ µ^(j)_{b^R_j C}` with this decomposition. Bits throughout. -/
theorem proposition_1 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    {k : ℕ} (l r : Fin k → ℕ) (W : Matrix (BHat l r) B ℂ) (hW : IsIsometry W) :
    relEnt (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)
        (omegaDT (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)) =
      ((-vnEntropy ρ + shannon (blockWeight (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)) +
        ∑ j ∈ Finset.univ.filter
            (fun j => blockWeight (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) j ≠ 0),
          blockWeight (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) j *
            (vnEntropy (sigmaBlk (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) j) +
              vnEntropy (chiBlk (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) j)) : ℝ) : EReal) ∧
    ∀ (p : Fin k → ℝ) (μL : (j : Fin k) → Matrix (A × Fin (l j)) (A × Fin (l j)) ℂ)
      (μR : (j : Fin k) → Matrix (Fin (r j) × C) (Fin (r j) × C) ℂ),
      IsDist p →
      (∀ j, 0 < p j → QAlgorithms.IsDensityMatrix (μL j) ∧ QAlgorithms.IsDensityMatrix (μR j)) →
      relEnt (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)
          (omegaDT (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)) ≤
        relEnt (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) (blockMarkov p μL μR) := by sorry

end QMarkovRobust
