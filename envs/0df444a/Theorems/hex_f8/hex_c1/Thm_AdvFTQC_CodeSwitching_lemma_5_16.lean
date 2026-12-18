-- Prove2me | Theorems.hex_f8.hex_c1.Thm_AdvFTQC_CodeSwitching_lemma_5_16
-- name    : AdvFTQC.CodeSwitching.lemma_5_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:41:17.760151+00:00
-- url     : https://prove2.me/theorems/f8c102e6-53a0-5613-8936-af0a60623209
-- title:
--   Lemma 5.16 — transversal $CCX^a$ is a fault-tolerant gadget for a multiplicative triple of CSS subsystem codes, $\lambda_{\rm out}=3\lambda_{\rm in}+\lambda_{\rm run}$
-- statement:
--   For $i\in[3]$ let $C^i=(C^i_X,C^i_Z)$ be an $[[n,k]]_q$ CSS subsystem code with CSS encoding map $\mathrm{Enc}_i:\mathbb F_q^{k+k'_i}\to(C^i_Z+C^{i\perp}_X)/(C^i_Z\cap C^{i\perp}_X)$. Assume that for all $x_1,x_2\in\mathbb F_q^k$, $\mathrm{Enc}_1(x_1,0^{k'_1})*\mathrm{Enc}_2(x_2,0^{k'_2})\subseteq\mathrm{Enc}_3(x_1*x_2,0^{k'_3})$ (36). For $\lambda_{\rm in},\lambda_{\rm run}\ge0$ let $\lambda_{\rm out}=3\lambda_{\rm in}+\lambda_{\rm run}$, $D^i_{\rm in}=(C^i,\mathrm{Enc}_i,\{|0^{k'_i}\rangle\langle0^{k'_i}|\},2^{[n]}|_{\ge\lambda_{\rm in}})$ and $D^i_{\rm out}=(C^i,\mathrm{Enc}_i,\{|0^{k'_i}\rangle\langle0^{k'_i}|\},2^{[n]}|_{\ge\lambda_{\rm out}})$. Then for every $a\in\mathbb F_q$ there is a quantum circuit $\mathcal Q$ using gate set $\{CCX^a\}$, space $|N|=3n$ and time $T=1$ such that $(\mathcal Q,2^{[n]\sqcup3}|_{\ge\lambda_{\rm run}},\bigsqcup_iD^i_{\rm in},\bigsqcup_iD^i_{\rm out})$ is a fault-tolerant gadget for the channel $\bar{\mathcal O}$ on $[k]^{\sqcup3}$ that applies the unitary $(CCX^a)^{\otimes k}$.
--
--   **Formalization Note** The three codes share the qudits $V$ and the logical register $K$; the gauge registers $K'_i$ may differ. (36) is `IsMultiplicativeTriple`. $(CCX^a)^{\otimes k}$ is `transversalCCX a`: logical qudits $j$ of copies 1 and 2 control logical qudit $j$ of copy 3.
--
--   Differences from the source:
--   - reading: (CCX^a)^{⊗k} on [k]^{⊔3} → controls the j-th logical qudits of copies 1, 2, target the j-th of copy 3, for every j; reason: the proof (p. 60) maps |x_1⟩|x_2⟩|x_3⟩ to |x_1⟩|x_2⟩|a x_1 ∗ x_2 + x_3⟩
--   - encoding: [n]^{⊔3}, [k]^{⊔3}, ⊔_{i∈[3]} D^i → sigma types over Fin 3; unionCode over Fin 3 with gauge registers K′ i; reason: Definition 3.26 with sigma types
--   - encoding: (36): products of cosets X ∗ Y = {x ∗ y} → IsMultiplicativeTriple: for all coset elements enc₁(x₁,0)+s₁, enc₂(x₂,0)+s₂ the product lies in enc₃(x₁∗x₂,0) + stab₃; reason: elementwise statement of the set inclusion
--   - encoding: [[n, k]]_q code on the qudits [n], logical qudits [k], gauge qudits [k′] → finite types V, K, K′ (n = |V|, k = |K|, k′ = |K′|); the encoding map as a linear lift (EncodedCode); reason: Lean convention; every [[n, k]] code is an instance with V = Fin n, and conversely
--   - reading: Q uses gate set {CCX^a}: each Q_t is a tensor product of gates of the set on disjoint qudits → UsesGateSet: each step is a product of gates of {CCX^a} on pairwise disjoint qudits, qudits not acted on are idle, and CF postselection blocks (if any) partition the postselection coordinates M; reason: Definition 3.18 does not mention idle qudits, but the paper's own circuits leave qudits idle (as in mission III)
--   - encoding: a quantum circuit Q using space N and time T → existential finite qudit type N', time T : ℕ, postselection coordinates M and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for "there exists a circuit"; the identification of N_in, N_out with the code qudits is the embedding of Definition 3.27
--   - encoding: E_run = 2^{[n]}|_{≥λ_run} (time T = 1) → badPow (atLeast (allSubsets N') λ_run) T together with T = 1; reason: 2^{N}|^{⊔T}_{≥λ} on N × [T] with T = 1 is 2^{N}|_{≥λ}; no instance changes
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.16 and Equation (36), p. 59

import Mathlib
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps
import Definitions.hex_54.hex_47.Def_AdvFTQC_CodeSwitching_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.16** (transversal `CCX`; arXiv:2608.16857v2, p. 59). For `i ∈ [3]` let
`C^i = (C^i_X, C^i_Z)` be an `[[n, k]]_q` CSS subsystem code on the qudits `V` (common logical
register `K`, gauge register `K'_i`) with CSS encoding map `Enc_i`, such that for all
`x₁, x₂ ∈ F_q^k`, `Enc_1(x₁, 0) ∗ Enc_2(x₂, 0) ⊆ Enc_3(x₁ ∗ x₂, 0)` (36). For `λ_in, λ_run ≥ 0` let
`λ_out = 3λ_in + λ_run`, and `D^i_in = (C^i, Enc_i, {|0^{k'_i}⟩⟨0^{k'_i}|}, 2^{[n]}|_{≥λ_in})`,
`D^i_out = (C^i, Enc_i, {|0^{k'_i}⟩⟨0^{k'_i}|}, 2^{[n]}|_{≥λ_out})`. Then for every `a ∈ F_q` there
is a quantum circuit `Q` using gate set `{CCX^a}`, space `|N| = 3n` and time `T = 1` such that
`(Q, 2^{[n]⊔3}|_{≥λ_run}, ⊔_i D^i_in, ⊔_i D^i_out)` is a fault-tolerant gadget for the channel on
`[k]^{⊔3}` that applies the unitary `(CCX^a)^{⊗k}` (controls in copies 1, 2, target in copy 3). -/
theorem lemma_5_16 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    {K' : Fin 3 → Type} [∀ i, Fintype (K' i)] [∀ i, DecidableEq (K' i)]
    (D : ∀ i, EncodedCode F V K (K' i)) (hD : ∀ i, (D i).IsCSSEncoding)
    (h36 : IsMultiplicativeTriple (D 0) (D 1) (D 2))
    (lamIn lamRun : ℝ) (hIn : 0 ≤ lamIn) (hRun : 0 ≤ lamRun) (a : F) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' (Σ _ : Fin 3, V) (Σ _ : Fin 3, V) M T),
      Q.UsesGateSet (IsCCXGateOf a) ∧ Fintype.card N' = 3 * Fintype.card V ∧ T = 1 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
        (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
          (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
            DecoratedCode F V K (K' i)))
        (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
          (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) (3 * lamIn + lamRun)⟩ :
            DecoratedCode F V K (K' i)))
        {transversalCCX a} := by sorry

end AdvFTQC.CodeSwitching
