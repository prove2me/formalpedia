-- Prove2me | Theorems.hex_e5.hex_45.Thm_TrapClifford_theorem_2_23
-- name    : TrapClifford.theorem_2_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:52.868189+00:00
-- url     : https://prove2.me/theorems/e545c5bb-e158-5fc1-b1c5-32a780f18e3f
-- title:
--   Theorem 2.23 — depth $O(\log^2 n)$ for all four actions, with unchanged sampling and size bounds
-- statement:
--   Theorems 2.14 and 2.17 admit modified samplers with the same sampling and circuit-size bounds whose circuits for $\mathrm{mult}$, $\mathrm{multT}$, $\mathrm{inv}$ and $\mathrm{invT}$ have depth $O(\log^2n)$. Depth is measured in bounded-fan-in linear circuits over $\mathbb F_q$ with unrestricted fan-out.
--
--   Formally, for $H=U^*_n$ and $H=\mathrm{GL}(n,\mathbb F_q)$, under each assumption (standard: every fixed $0<\delta<1$ with $\tilde O(n^{1+\delta})$; strong: $\tilde O(n)$), there is a sampler with all the guarantees of Theorem 2.14, resp. 2.17. With overwhelming probability its four circuits also have depth at most $C\log_2^2(n+2)$.
--
--   Differences from the source:
--   - reading: the standard (dual) ring-LPN assumption (Conjecture 2.4, 'for a suitable noise rate') → StdLPN: Conjecture 2.4 for every noise rate with 0 < ε(n) < 1/4 for all n and nε(n)/log² n → ∞; reason: the proofs (Lemma 2.8) apply the conjecture to every rate in this range
--   - reading: the strong (dual) ring-LPN assumption (Conjecture 2.5) → StrongLPN: some α ∈ (0,1) such that every quantum algorithm run within ⌊2^{(nε(n))^α}⌋ steps has advantage ≤ 2^{−(nε(n))^α} for large n, for every admissible rate; reason: Conjecture 2.5 as printed; a time-T distinguisher is a QAlg with budget T
--   - reading: sampling time / running time of an algorithm (word RAM with Θ(log n)-bit words, footnote 2) → the number of steps of a word-RAM machine (`Machine`, word size κ(⌊log₂ n⌋+1) bits, uniformly random words) on input [n, m(n)] (samplers) or the encoded input; reason: footnote 2 fixes the model; one program for all n is the uniform reading of 'efficiently samplable'
--   - reading: C_{f,M} 'can be evaluated in time T on every input' → C_{f,M} is a linear arithmetic circuit over F_q (gates x+y and c·x) with at most T gates; reason: Remark 2.12: every trapdoor circuit of the paper is linear; the proofs bound circuit size, and a size-s linear circuit is evaluated in O(s) steps
--   - encoding: Õ(f) = O(f · polylog n) → C · f(n) · log₂(n+2)^K for constants C, K; reason: Section 1.3 definition of Õ; the shift by 2 changes finitely many n and keeps the factor ≥ 1
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
--   - reading: QPT distinguisher → a quantum algorithm (QAlg: a word-RAM computation outputs a circuit over X, H, P, T, CX, run on |0…0⟩ and fully measured, then word-RAM post-processing) whose total step count plus gate count is at most (n+2)^k; reason: the standard uniform model of quantum polynomial time with a finite universal gate set; the paper fixes none
--   - encoding: the distinguisher receives the explicit matrix M → the input word list [n] followed by the entries of M row by row, each field element coded through the fixed bijection F_q ≃ Fin q; reason: Remark 2.3; the paper fixes no encoding
--   - encoding: a sampled tuple (M, {C_{f_i,M}}) → the sampler output: the encoded linear circuits C_mult, C_{f_1}, … followed by auxiliary words; M is the matrix computed by C_mult; reason: Remark 2.3: the trapdoor is the succinct description of M and the distinguisher gets the explicit M; every distribution of the paper supports mult
--   - encoding: inv(H, x) = H⁻¹x, or ⊥ if H is singular (and invT likewise) → supporting inv (invT) requires the sampled matrix to be invertible and the circuit to compute M⁻¹x ((Mᵀ)⁻¹x); reason: inv, invT are only supported on U*_n and GL(n, F_q), whose matrices are all invertible
--   - generalization: 'we also assume that the initial dimension n is a large power of 2' → every n; reason: the statement specializes to powers of two; other n reduce to the next power of two by taking the leading principal block (triangular factors restrict to their leading blocks)
--   - encoding: depth O(log² n) → C · log₂(n+2)² w.o.p.; reason: constant shift of the logarithm
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 16, Theorem 2.23

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Theorem 2.23 (Depth optimization)** (Hhan–Lee, arXiv:2610.01848v1, p. 16). Theorems 2.14
and 2.17 admit modified samplers with the same sampling and circuit-size bounds, whose circuits
for `mult`, `multT`, `inv` and `invT` have depth `O(log² n)` (bounded fan-in linear circuits
over `F_q`, unrestricted fan-out), with overwhelming probability. -/
theorem theorem_2_23 (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∀ H ∈ [invUpper F, glMat F],
      (StdLPN F → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ S : Machine, TrapMatGuarantee H [MatMap.multT, MatMap.inv, MatMap.invT]
            (fun n => (n : ℝ) ^ (1 + δ)) S ∧
          ∃ C : ℕ, ∀ i ≤ 3, DepthIn (F := F) S id i (fun n => C * polylog 2 n)) ∧
      (StrongLPN F →
        ∃ S : Machine, TrapMatGuarantee H [MatMap.multT, MatMap.inv, MatMap.invT]
            (fun n => (n : ℝ)) S ∧
          ∃ C : ℕ, ∀ i ≤ 3, DepthIn (F := F) S id i (fun n => C * polylog 2 n)) := by sorry

end TrapClifford
