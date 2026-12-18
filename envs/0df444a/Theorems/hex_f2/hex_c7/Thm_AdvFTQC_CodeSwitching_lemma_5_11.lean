-- Prove2me | Theorems.hex_f2.hex_c7.Thm_AdvFTQC_CodeSwitching_lemma_5_11
-- name    : AdvFTQC.CodeSwitching.lemma_5_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:41:13.927679+00:00
-- url     : https://prove2.me/theorems/f2c75d01-5806-5d2c-b187-7d1682c8ac58
-- title:
--   Lemma 5.11 — transversal Hadamard is a fault-tolerant gadget from $(C,\mathrm{Enc})$ to the dualization $(C^\perp,\mathrm{Enc}^\perp)$ for $H^{\otimes k}$ (corrected: label $\mathcal E_{\rm out}$)
-- statement:
--   Let $C=(C_X,C_Z)$ be an $[[n,k]]_q$ CSS subsystem code with CSS encoding map $\mathrm{Enc}:\mathbb F_q^{k+k'}\to(C_Z+C_X^\perp)/(C_Z\cap C_X^\perp)$, and let $C^\perp$, $\mathrm{Enc}^\perp$ be its dualization and dual encoding map (Definition 5.9, Lemma 5.10). For $\lambda_{\rm in},\lambda_{\rm run}\ge0$ let $\lambda_{\rm out}=\lambda_{\rm in}+\lambda_{\rm run}$. For $\Gamma_{\rm in}\subseteq\mathbb C^{\mathbb F_q^{k'}\times\mathbb F_q^{k'}}$ let $\Gamma_{\rm out}=\{H^{\otimes k'}\gamma(H^\dagger)^{\otimes k'}:\gamma\in\Gamma_{\rm in}\}$, $D_{\rm in}=(C,\mathrm{Enc},\Gamma_{\rm in},2^{[n]}|_{\ge\lambda_{\rm in}})$ and $D_{\rm out}=(C^\perp,\mathrm{Enc}^\perp,\Gamma_{\rm out},\mathcal E_{\rm out}=2^{[n]}|_{\ge\lambda_{\rm out}})$. Then there is a quantum circuit $\mathcal Q$ using gate set $\{H\}$, space $|N|=n$ and time $T=1$ such that $(\mathcal Q,2^{[n]}|_{\ge\lambda_{\rm run}},D_{\rm in},D_{\rm out})$ is a fault-tolerant gadget for the channel $\bar{\mathcal O}$ that applies the unitary $H^{\otimes k}$.
--
--   **Formalization Note** $\mathrm{Enc}^\perp$ enters as any encoded code `Dp` with `IsDualEncoding D Dp`. By Lemma 5.10 this is the unique dual, and `IsDualEncoding` includes that $\mathrm{Enc}$ is a CSS encoding map. $H^{\otimes k}$ and $H^{\otimes k'}$ are `hadamardPow` on $K$ and $K'$.
--
--   Differences from the source:
--   - correction: D_out = (C^⊥, Enc^⊥, Γ_out, E_in = 2^{[n]}|_{≥λ_out}) → the bad sets of D_out are 2^{[n]}|_{≥λ_out} (E_out); reason: label typo: an output code carries E_out (Definition 3.27, and D_out of Lemmas 5.13, 5.14 on pp. 57-58); the value 2^{[n]}|_{≥λ_out} is printed and is what is formalized. No case is excluded
--   - encoding: C^⊥, Enc^⊥ "as in Definition 5.9 and Lemma 5.10" → any Dp with IsDualEncoding D Dp (which includes that Enc is a CSS encoding map); reason: Lemma 5.10 gives existence and uniqueness of the dual, so quantifying over every dual is the paper's Enc^⊥
--   - encoding: [[n, k]]_q code on the qudits [n], logical qudits [k], gauge qudits [k′] → finite types V, K, K′ (n = |V|, k = |K|, k′ = |K′|); the encoding map as a linear lift (EncodedCode); reason: Lean convention; every [[n, k]] code is an instance with V = Fin n, and conversely
--   - reading: Q uses gate set {H}: each Q_t is a tensor product of gates of the set on disjoint qudits → UsesGateSet: each step is a product of gates of {H} on pairwise disjoint qudits, qudits not acted on are idle, and CF postselection blocks (if any) partition the postselection coordinates M; reason: Definition 3.18 does not mention idle qudits, but the paper's own circuits leave qudits idle (as in mission III)
--   - encoding: a quantum circuit Q using space N and time T → existential finite qudit type N', time T : ℕ, postselection coordinates M and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for "there exists a circuit"; the identification of N_in, N_out with the code qudits is the embedding of Definition 3.27
--   - encoding: E_run = 2^{[n]}|_{≥λ_run} (time T = 1) → badPow (atLeast (allSubsets N') λ_run) T together with T = 1; reason: 2^{N}|^{⊔T}_{≥λ} on N × [T] with T = 1 is 2^{N}|_{≥λ}; no instance changes
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.11, p. 56

import Mathlib
import Definitions.hex_27.hex_3d.Def_AdvFTQC_CodeSwitching_DualEncoding
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps
import Definitions.hex_54.hex_47.Def_AdvFTQC_CodeSwitching_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.11** (transversal Hadamard; arXiv:2608.16857v2, p. 56). Let `C = (C_X, C_Z)` be an
`[[n, k]]_q` CSS subsystem code on the qudits `V` (`n = |V|`, logical register `K`, gauge register
`K'`) with CSS encoding map `Enc`, and let `C^⊥`, `Enc^⊥` be its dualization and the dual encoding
map (Definition 5.9, Lemma 5.10). For `λ_in, λ_run ≥ 0` let `λ_out = λ_in + λ_run`. For a set
`Γ_in` of operators on `F_q^{K'}` let `Γ_out = {H^{⊗k'} γ (H†)^{⊗k'} : γ ∈ Γ_in}`, and
`D_in = (C, Enc, Γ_in, 2^{[n]}|_{≥λ_in})`, `D_out = (C^⊥, Enc^⊥, Γ_out, 2^{[n]}|_{≥λ_out})`. Then
there is a quantum circuit `Q` using gate set `{H}`, space `|N| = n` and time `T = 1` such that
`(Q, 2^{[n]}|_{≥λ_run}, D_in, D_out)` is a fault-tolerant gadget for the channel that applies the
unitary `H^{⊗k}`. -/
theorem lemma_5_11 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype K']
    [DecidableEq K']
    (D Dp : EncodedCode F V K K') (hDp : IsDualEncoding D Dp)
    (lamIn lamRun : ℝ) (hIn : 0 ≤ lamIn) (hRun : 0 ≤ lamRun) (Γin : Set (Op F K')) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' V V M T),
      Q.UsesGateSet IsHadamardGate ∧ Fintype.card N' = Fintype.card V ∧ T = 1 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
        (⟨D, Γin, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K')
        (⟨Dp, (fun γ => (hadamardPow : Op F K') * γ * (hadamardPow : Op F K')ᴴ) '' Γin,
          atLeast (allSubsets V) (lamIn + lamRun)⟩ : DecoratedCode F V K K')
        {sandwich (hadamardPow : Op F K) (hadamardPow : Op F K)ᴴ} := by sorry

end AdvFTQC.CodeSwitching
