-- Prove2me | Theorems.hex_fa.hex_1c.Thm_ObfArbQC_claim_4_11
-- name    : ObfArbQC.claim_4_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:03.083615+00:00
-- url     : https://prove2.me/theorems/fa1c95c9-80b5-57a7-b4a1-adee618ed1fa
-- title:
--   Claim 4.11: correcting $V_1^\dagger(U\otimes I_{n'})V_0$ to a unitary fixing $|1^{m'-n}\rangle\langle1^{m'-n}|\otimes I_n$
-- statement:
--   There is an absolute constant $C>0$ such that the following holds. Let $m'=r+n'$, $\Pi=|1^{m'-n}\rangle\langle1^{m'-n}|\otimes I_n$, let $V_0,V_1\in\mathcal U(2^{m'})$, $U\in\mathcal U(2^{m'-n'})$ and $\epsilon\ge0$ with
--   $$\big\|V_1^\dagger(U\otimes I_{n'})V_0\,\Pi-\Pi\big\|_{\mathsf{op}}\le\sqrt\epsilon .$$
--   Then there is $U'\in\mathcal U(2^{m'})$ with
--
--   1. $\|V_1^\dagger(U\otimes I_{n'})V_0-U'\|_{\mathsf{op}}\le C\sqrt\epsilon$, and
--   2. $U'\Pi=\Pi$.
--
--   In the proof of Theorem 4.10, $V_0,V_1$ are unitary extensions of $\Phi_0,\Phi_1$ with $\|\Phi_0-\Phi_1\|_\diamond\le\epsilon$, and the claim produces extensions $\tilde V_0=(U\otimes I_{n'})V_0$, $\tilde V_1=V_1U'$ within $O(\sqrt\epsilon)$ of each other.
--
--   Differences from the source:
--   - reading: O(√ε) → C·√ε for one absolute constant C > 0 chosen before all data; reason: big-O in the claim is uniform
--   - generalization: V_0, V_1 unitary extensions of Φ_0, Φ_1 on m' ≥ n + 2n' qubits, U from Theorem 2.1, with the displayed inequality → any unitaries V_0, V_1, U, any r, n, n' and any ε ≥ 0 satisfying the displayed inequality; reason: the claim uses only the inequality; the paper's instance is a special case
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Claim 4.11, p. 35 (PDF 35)

import Mathlib
import Definitions.hex_50.hex_57.Def_ObfArbQC_Prelim_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Claim 4.11** (arXiv:2601.08969v2, p. 35): there is an absolute constant `C` such that, with
`Π = |1^{m'−n}⟩⟨1^{m'−n}| ⊗ I_n` on `m' = r + n'` qubits, whenever unitaries `V₀, V₁ ∈ U(2^{m'})` and
`U ∈ U(2^{m'−n'})` satisfy `‖V₁†(U ⊗ I_{n'})V₀ Π − Π‖_op ≤ √ε`, some `U' ∈ U(2^{m'})` has
`‖V₁†(U ⊗ I_{n'})V₀ − U'‖_op ≤ C √ε` and `U'Π = Π`. -/
theorem claim_4_11 : ∃ C : ℝ, 0 < C ∧
    ∀ (r n n' : ℕ) (V0 V1 : UGrp (Bits (r + n'))) (U : UGrp (Bits r)) (ε : ℝ), 0 ≤ ε →
      opNorm ((V1 : QOp (r + n'))ᴴ * (kronIdU n' U : QOp (r + n')) * (V0 : QOp (r + n')) *
          ancOnes (r + n') (1 : QOp n) - ancOnes (r + n') (1 : QOp n)) ≤ Real.sqrt ε →
      ∃ U' : UGrp (Bits (r + n')),
        opNorm ((V1 : QOp (r + n'))ᴴ * (kronIdU n' U : QOp (r + n')) * (V0 : QOp (r + n')) -
            (U' : QOp (r + n'))) ≤ C * Real.sqrt ε ∧
          (U' : QOp (r + n')) * ancOnes (r + n') (1 : QOp n) = ancOnes (r + n') (1 : QOp n) := by sorry

end ObfArbQC
