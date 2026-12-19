-- Prove2me | Theorems.hex_f0.hex_7f.Thm_TrapClifford_inverse_composition
-- name    : TrapClifford.inverse_composition
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:30.963921+00:00
-- url     : https://prove2.me/theorems/f07fa198-4b3c-59db-a41e-4a1e1cbab989
-- title:
--   Section 3.2 (unnumbered) — inverse actions $\mathrm{app}^{-1}$, $\mathrm{tab}^{-1}$; inversion and composition of trapdoored $F(a,b,\Gamma,\Delta)$
-- statement:
--   1. The construction of Theorem 3.1 also supports the inverse actions $\mathrm{app}^{-1}(F,|\psi\rangle)=F^{-1}|\psi\rangle$ and
--   $$\mathrm{tab}^{-1}(F,[p_1,p_2]^T)=[\Delta^{-1}p_1,\ \Gamma\Delta^{-1}p_1+\Delta^Tp_2]^T$$
--   with the same asymptotic bounds, for $H=\bar{\mathcal F}_n$ and $H=\bar{\mathcal B}_n$, under each assumption.
--   2. Let $F_i=F(a_i,b_i,\Gamma_i,\Delta_i)\in\bar{\mathcal F}_n$ ($i=1,2$) have trapdoors with circuit-size bound $T$: the Pauli vectors, and circuits for $\mathrm{app}$, $\mathrm{app}^{-1}$, $\mathrm{tab}$, $\mathrm{tab}^{-1}$, $\Gamma$, $\Delta$, $\Delta^{-1}$, $\Delta^{-T}$, $\Delta^T$. Fixed machines then compute:
--      - in time $O(T)$, circuits of size $O(T)$ for $\mathrm{app}$, $\mathrm{app}^{-1}$, $\mathrm{tab}$, $\mathrm{tab}^{-1}$ of $F_1\circ F_2$ (apply $F_2$ first) and of $F_1^{-1}$, by composing the circuits already constructed, without recovering the new Pauli corrections;
--      - in time $O(nT)$, full trapdoors of $F_1\circ F_2$ and of $F_1^{-1}$. These consist of the recovered Pauli correction vectors and $O(T)$-size circuits for the transformed matrix parameters and their inverse and transpose actions. The parameters are those of [BM21, Proposition 1], e.g. $F_1\circ F_2=F(a_1\oplus\Delta_1a_2,\,b_{12},\,\Gamma_2+\Delta_2^T\Gamma_1\Delta_2,\,\Delta_1\Delta_2)$ up to phase.
--
--   The sizes and times are written $O(T+n)$ and $O(n(T+n))$. They hold uniformly over polynomially bounded bounds $T\le(n+2)^k$, for every fixed $k$ (the machines and the constant may depend on $k$).
--
--   Differences from the source:
--   - reading: the standard / strong (dual) ring-LPN assumption in Section 3 → StdLPN / StrongLPN over F₂; reason: Section 3: 'Throughout this section, the underlying field is F₂'
--   - reading: the standard (dual) ring-LPN assumption (Conjecture 2.4, 'for a suitable noise rate') → StdLPN: Conjecture 2.4 for every noise rate with 0 < ε(n) < 1/4 for all n and nε(n)/log² n → ∞; reason: the proofs (Lemma 2.8) apply the conjecture to every rate in this range
--   - reading: the strong (dual) ring-LPN assumption (Conjecture 2.5) → StrongLPN: some α ∈ (0,1) such that every quantum algorithm run within ⌊2^{(nε(n))^α}⌋ steps has advantage ≤ 2^{−(nε(n))^α} for large n, for every admissible rate; reason: Conjecture 2.5 as printed; a time-T distinguisher is a QAlg with budget T
--   - reading: sampling time / running time of an algorithm (word RAM with Θ(log n)-bit words, footnote 2) → the number of steps of a word-RAM machine (`Machine`, word size κ(⌊log₂ n⌋+1) bits, uniformly random words) on input [n, m(n)] (samplers) or the encoded input; reason: footnote 2 fixes the model; one program for all n is the uniform reading of 'efficiently samplable'
--   - encoding: Õ(f) = O(f · polylog n) → C · f(n) · log₂(n+2)^K for constants C, K; reason: Section 1.3 definition of Õ; the shift by 2 changes finitely many n and keeps the factor ≥ 1
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
--   - reading: QPT distinguisher → a quantum algorithm (QAlg: a word-RAM computation outputs a circuit over X, H, P, T, CX, run on |0…0⟩ and fully measured, then word-RAM post-processing) whose total step count plus gate count is at most (n+2)^k; reason: the standard uniform model of quantum polynomial time with a finite universal gate set; the paper fixes none
--   - reading: Q_app,F uses O(T) basic Clifford gates X, H, P, CX and r = O(T) ancillary qubits, Q_app,F(|ψ⟩|0⟩^{⊗r}) = F|ψ⟩|0⟩^{⊗r} → a circuit over {X, H, P, CX} with at most T gates and at most T ancilla qubits that implements F with clean ancillas up to one global phase, for every |ψ⟩; reason: operators are taken modulo global phase (P̄_n, C̄_n, p. 17)
--   - reading: C_{f,M} 'can be evaluated in time T on every input' → C_{f,M} is a linear arithmetic circuit over F_q (gates x+y and c·x) with at most T gates; reason: Remark 2.12: every trapdoor circuit of the paper is linear; the proofs bound circuit size, and a size-s linear circuit is evaluated in O(s) steps
--   - encoding: trapdoor tuple (F, Q_app,F, C_tab,F) → sampler output: encoded quantum circuits, then linear circuits over F₂, then auxiliary words; the operator is the one implemented by Q_app; reason: Remark 2.3; the paper fixes no encoding
--   - encoding: O(T(n)) and O(nT(n)) → C₀ (T + n) and C₀ (n+1)(T + n); reason: T(n) ≥ n for every trapdoor of the paper; the shift only matters for degenerate T
--   - reading: circuit-size bound T(n) → any real bound T ≤ (n+2)^k, for every fixed k (machines and constant chosen per k); reason: the paper's T(n) is Õ(n^{1+δ}) or Õ(n), hence polynomial; a word RAM with Θ(log n)-bit words (footnote 2) cannot read an input of superpolynomial length, so the claim is about polynomial T
--   - reading: F₁, F₂ with 'trapdoors as above with circuit-size bound T(n)' → trapdoor records (a, b and circuits for app, app⁻¹, tab, tab⁻¹, Γ, Δ, Δ⁻¹, Δ^{−T}, Δᵀ), all correct and of size and ancilla count ≤ T; reason: the circuits the paragraph says are retained by the construction
--   - generalization: trapdoors produced by the construction of Theorem 3.1 → every trapdoor record of an element of F̄_n with bound T; reason: sampled trapdoors are such records
--   - reading: the Pauli correction vectors b₋, b₁₂ 'can be recovered' and the parameter identities [BM21, Prop. 1] → the output is a trapdoor record of some parameter p with F(p) = F₁ ∘ F₂ (resp. F₁⁻¹) up to phase; p is unique, so it is the parameter of the identities; reason: the identities are quoted from [BM21]; the parametrization is injective modulo phase
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 20, Section 3.2 (paragraphs after Theorem 3.1)

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
import Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Section 3.2, inverse and composition actions** (unnumbered; Hhan–Lee,
arXiv:2610.01848v1, p. 20).

1. The construction of Theorem 3.1 also supports the inverse actions `app⁻¹` and `tab⁻¹` with the
   same asymptotic bounds (both `H = F̄_n` and `H = B̄_n`, under each assumption).
2. When `F₁ = F(p₁)`, `F₂ = F(p₂) ∈ F̄_n` have trapdoors with circuit-size bound `T`: composing
   the action circuits gives `O(T)`-size circuits for `app`, `app⁻¹`, `tab`, `tab⁻¹` of `F₁ ∘ F₂`
   and of `F₁⁻¹`, constructed in time `O(T)`; and full trapdoors of `F₁ ∘ F₂` and `F₁⁻¹` — their
   recovered Pauli correction vectors and `O(T)`-size circuits for the transformed matrix
   parameters and their inverse and transpose actions — are computed in time `O(nT)`.
   (Sizes and times are `O(T + n)` and `O(n(T + n))`, uniformly over polynomially bounded
   `T ≤ (n+2)^k`, the machines and constant depending on `k`: the trapdoors of the paper have
   `T(n) = Õ(n^{1+δ})` or `Õ(n)`, and a word RAM with `Θ(log n)`-bit words cannot address an input
   of superpolynomial length.) -/
theorem inverse_composition :
    ((StdLPN (ZMod 2) → ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ borel : Bool,
        ∃ S : Machine, IsTrapHFDist borel true S ∧
          CliffTildeBounds true S (fun n => (n : ℝ) ^ (1 + δ))) ∧
      (StrongLPN (ZMod 2) → ∀ borel : Bool,
        ∃ S : Machine, IsTrapHFDist borel true S ∧ CliffTildeBounds true S (fun n => (n : ℝ)))) ∧
    ∀ k : ℕ, ∃ (Pq Pt : Machine) (C₀ : ℕ), ∀ (n : ℕ) (T : ℝ) (p₁ p₂ : HFParam n) (t₁ t₂ : HFTrap),
      T ≤ ((n : ℝ) + 2) ^ k →
      p₁ ∈ hfParams n false → p₂ ∈ hfParams n false → t₁.IsFor p₁ T → t₂.IsFor p₂ T →
      Pq.probWithin n (0 :: n :: (t₁.encode ++ t₂.encode)) ⌊(C₀ : ℝ) * (T + n)⌋₊
          (ActionCircuitsFor (hfUnitary p₁ * hfUnitary p₂) (tabHF p₁ * tabHF p₂)
            (tabInvHF p₂ * tabInvHF p₁) (C₀ * (T + n))) = 1 ∧
      Pq.probWithin n (1 :: n :: t₁.encode) ⌊(C₀ : ℝ) * (T + n)⌋₊
          (ActionCircuitsFor (hfUnitary p₁)⁻¹ (tabInvHF p₁) (tabHF p₁) (C₀ * (T + n))) = 1 ∧
      Pt.probWithin n (0 :: n :: (t₁.encode ++ t₂.encode)) ⌊(C₀ : ℝ) * (n + 1) * (T + n)⌋₊
          (fun o => ∃ (p : HFParam n) (t : HFTrap), p ∈ hfParams n false ∧
            (∃ c : ℂ, ‖c‖ = 1 ∧ hfUnitary p = c • (hfUnitary p₁ * hfUnitary p₂)) ∧
            t.IsFor p (C₀ * (T + n)) ∧ o = t.encode) = 1 ∧
      Pt.probWithin n (1 :: n :: t₁.encode) ⌊(C₀ : ℝ) * (n + 1) * (T + n)⌋₊
          (fun o => ∃ (p : HFParam n) (t : HFTrap), p ∈ hfParams n false ∧
            (∃ c : ℂ, ‖c‖ = 1 ∧ hfUnitary p = c • (hfUnitary p₁)⁻¹) ∧
            t.IsFor p (C₀ * (T + n)) ∧ o = t.encode) = 1 := by sorry

end TrapClifford
