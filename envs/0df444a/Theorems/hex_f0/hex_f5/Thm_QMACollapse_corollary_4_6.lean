-- Prove2me | Theorems.hex_f0.hex_f5.Thm_QMACollapse_corollary_4_6
-- name    : QMACollapse.corollary_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:21.105114+00:00
-- url     : https://prove2.me/theorems/f0f578aa-4ed2-597d-86f9-ea5fc7b02983
-- title:
--   Corollary 4.6: singular value amplification by (1−δ)/√c with a projector, up to ζ, by a circuit of size poly(s, 1/c, 1/δ, log(1/ζ))
-- statement:
--   Let $U$ be a unitary and $\Pi_{in},\Pi_{out}$ projectors such that $U$, $U^\dagger$ and coherent tests of the projectors are implementable by circuits of size at most $s$; let $\delta,\zeta\in(0,1/2)$ and $K=\Pi_{out}U\Pi_{in}$. If $c>0$ and $\|K\|\le\sqrt c<1-\delta$, there is a unitary $W$ (using one additional qubit $C$) implementable by a circuit of size at most $\mathrm{poly}(s,1/c,1/\delta,\log(1/\zeta))$, for one fixed polynomial, such that with $L=(\langle0|_C\otimes\Pi_{out})W(|0\rangle_C\otimes\Pi_{in})$, for every register $R$, every normalized $|\psi\rangle$ in the image of $\Pi_{in}\otimes I_R$ and every projector $\Pi$,
--   $$\|\Pi(L\otimes I_R)|\psi\rangle\|^2\ge\frac{(1-\delta)^2}{c}\|\Pi(K\otimes I_R)|\psi\rangle\|^2-\zeta.$$
--
--   Differences from the source:
--   - reading: U, Π_in, Π_out, K, δ, ζ 'as above' (Lemma 4.5) → Lemma 4.5's setting as hypotheses: U unitary, Π_in, Π_out projectors, U, U† and both coherent tests implementable by circuits of size ≤ s, δ, ζ ∈ (0, 1/2); γ (not used by the corollary) omitted; reason: Lemma 4.5 is excluded from the mission; its setting is what 'as above' refers to
--   - encoding: quantum circuits of size at most s → circuits of arbitrary one- and two-qubit unitary gates on the register and ancillas returned to |0⟩, size = gates + ancillas; reason: Lemma 4.5 (GSLW19) uses exact rotations
--   - encoding: poly(s, 1/c, 1/δ, log(1/ζ)) → C · (s + 1/c + 1/δ + ln(1/ζ) + 2)^k with C, k fixed before all data; reason: every polynomial in these quantities is bounded so, and conversely
--   - encoding: any register R; the extra qubit C → any finite type R; C is the last qubit of W's register; reason: same objects
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Corollary 4.6, p. 16

import Mathlib
import Definitions.hex_fa.hex_92.Def_QMACollapse_SearchGame

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Corollary 4.6** (p. 16), in the setting of Lemma 4.5: `U` a unitary and `Π_in`, `Π_out`
projectors such that `U`, `U†` and the coherent tests of the projectors are implementable by
circuits of size at most `s`, `δ, ζ ∈ (0, 1/2)`, `K = Π_out U Π_in`. If `c > 0` and
`‖K‖ ≤ √c < 1 − δ`, there is a unitary `W` (on the register and one extra qubit `C`) implementable
by a circuit of size at most `poly(s, 1/c, 1/δ, log(1/ζ))`, one fixed polynomial, such that with
`L = (⟨0|_C ⊗ Π_out) W (|0⟩_C ⊗ Π_in)`, for every register `R`, normalized `|ψ⟩` in the image of
`Π_in ⊗ I_R` and projector `Π`:
`‖Π (L ⊗ I_R) |ψ⟩‖² ≥ ((1 − δ)²/c) ‖Π (K ⊗ I_R) |ψ⟩‖² − ζ`. -/
theorem corollary_4_6 : ∃ C k : ℕ, ∀ (n s : ℕ) (U Pin Pout : Matrix (Basis n) (Basis n) ℂ),
    U ∈ Matrix.unitaryGroup (Basis n) ℂ → IsProjector Pin → IsProjector Pout →
    ImplementsWithin U s → ImplementsWithin Uᴴ s →
    ImplementsWithin (coherentTest Pin) s → ImplementsWithin (coherentTest Pout) s →
    ∀ δ ζ c : ℝ, 0 < δ → δ < 1 / 2 → 0 < ζ → ζ < 1 / 2 → 0 < c →
      opNorm (Pout * U * Pin) ≤ Real.sqrt c → Real.sqrt c < 1 - δ →
      ∃ W : Matrix (Basis (n + 1)) (Basis (n + 1)) ℂ,
        W ∈ Matrix.unitaryGroup (Basis (n + 1)) ℂ ∧
        ImplementsWithin W (C * ((s : ℝ) + 1 / c + 1 / δ + Real.log (1 / ζ) + 2) ^ k) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R] (ψ : EuclideanSpace ℂ (Basis n × R))
          (Pi : Matrix (Basis n × R) (Basis n × R) ℂ),
          ‖ψ‖ = 1 → act (Pin ⊗ₖ (1 : Matrix R R ℂ)) ψ = ψ → IsProjector Pi →
          (1 - δ) ^ 2 / c * ‖act Pi (act ((Pout * U * Pin) ⊗ₖ (1 : Matrix R R ℂ)) ψ)‖ ^ 2 - ζ ≤
            ‖act Pi (act (blockZero W Pin Pout ⊗ₖ (1 : Matrix R R ℂ)) ψ)‖ ^ 2 := by sorry

end QMACollapse
