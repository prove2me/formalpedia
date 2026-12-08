-- Prove2me | Theorems.hex_eb.hex_6e.Thm_QObliqueEig_corollary_18
-- name    : QObliqueEig.corollary_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:16.515224+00:00
-- url     : https://prove2.me/theorems/eb6e9570-6aeb-5db6-a356-fe8c432d7953
-- title:
--   Corollary 18 — block encoding the stabilizing solution X = −Π₂⁺Π₁ of the continuous-time algebraic Riccati equation
-- statement:
--   There are absolute constants $C>0$, $k\in\mathbb N$ such that for every $N$, oracle ancilla register and known bounds $\alpha_J>0$, $c\ge1$, $\delta>0$, $\beta>0$, $\sigma>0$, $\varepsilon>0$, a fixed query algorithm with at most $C\frac{c^2\alpha_J\beta^2}{\sigma\delta}\log^k(2+\frac{c\alpha_J\beta}{\sigma\delta\varepsilon})$ queries (116) and normalization factor $\alpha_X\le Cc\beta/\sigma$ (115) works for all $P,Q,R\in\mathbb C^{N\times N}$ with $Q,R$ Hermitian: with $J=\begin{bmatrix}P&-Q\\-R&-P^\dagger\end{bmatrix}$, $\Pi_{\rm in}=[\Pi_1\ \Pi_2]$ its projector onto the antistable (right-half-plane) invariant subspace with $\|\Pi_{\rm in}\|\le\beta$ and $\sigma\le\mathrm{Sval}_{\min}(\Pi_2)$, whenever $J_{\rm in}$, $J_{\rm out}$ admit spectral sets with constant $c$ satisfying (107) with $\alpha_J$, it block encodes $X=-\Pi_2^+\Pi_1$ (the stabilizing solution of $XQX-XP-P^\dagger X-R=0$ by [35]) with normalization $\alpha_X$ and accuracy $\varepsilon$, from every exact block encoding of $J/\alpha_J$.
--
--   Differences from the source:
--   - reading: "the stabilizing solution X can be block encoded" block encodes the target with the stated normalization and O(·) queries → there is an absolute constant C > 0, quantified before the dimension N, the oracle ancilla register and every bound, such that for all known bounds there EXISTS a fixed QueryAlg (its workspace and unitaries depend only on N, the oracle ancilla and the bounds, never on the input matrix or the oracle) whose query count is at most C × the printed cost and whose normalization factor is at most C × the printed normalization, and which block encodes the target for every admissible input matrix and every exact block encoding of it; reason: complexity convention on p. 20 ("the parameters are known bounds … the algorithms use these bounds to choose their internal parameters"); the specific circuit is the proof witness, since its inversion step (Lemma 4, quoted from [14, 28]) is itself existential; quantifying C first keeps O(·) uniform
--   - reading: ‖Π_in‖, α_A, c, δ (and κ_V in clause 2) → known bounds: β ≥ ‖Π_in‖ replaces ‖Π_in‖ in the costs, and the cost/normalization parameters are the given bounds; reason: p. 20: "the stated costs hold with the bounds in place of the exact values"
--   - reading: log x (and polylog x) in the query counts → Real.log (2 + x) (polylog x := (Real.log (2 + x))^k with an absolute exponent k quantified with C); reason: keeps every bound positive for all ε > 0 and all parameter values; the same asymptotics as ε → 0
--   - encoding: queries to the block encoding → query gates between fixed unitaries, each the oracle or its adjoint, controlled on chosen workspace basis states (QueryAlg.run); the query count is the number of query gates; reason: Lemma 5 (p. 21) uses the controlled block encoding and its inverse; an uncontrolled query is the case ctrl ≡ true
--   - encoding: block encoding of X/α with normalization factor α and accuracy ε → IsBlockEnc / QueryAlg.Encodes: ‖α (⟨0|⊗I)U(|0⟩⊗I) − X‖ ≤ ε in spectral norm; the input oracle is exact (ε = 0); reason: definition on pp. 5–6 and 20
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: g(B) for g analytic on a neighbourhood of K → holomorphic functional calculus by Hermite interpolation (holCalc/matFun/endFun); reason: for g analytic on an open set containing the spectrum this is the Riesz–Dunford value g(B) of p. 11 and p. 31
--   - reading: "the stabilizing solution X = −Π_2⁺Π_1 of the CARE" → target matrix X := −Π_2⁺Π_1 (riccatiSol), no conjunct that X solves the CARE; reason: the identification is quoted from [35] on p. 36, not proved in the paper
--   - encoding: σ > 0 a lower bound on Sval_min(Π_2) → IsSvalLowerBound σ Π_2: σ‖v‖ ≤ ‖Π_2 v‖ for every v ⊥ Ker Π_2; reason: equivalent to every nonzero singular value being ≥ σ
--   - encoding: projector onto the antistable invariant subspace → spectralProj J rhp; reason: by Lemma 1
--   - encoding: block encoding of the N × N matrix X → the output block read on the first N system coordinates (Sum.inl) of the 2N-dimensional system; reason: a fixed permutation moves any block of the output there; the remaining system qubit is an ancilla
-- source:
--   arXiv:2609.40254v1, Corollary 18, p. 36

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
import Definitions.hex_2c.hex_83.Def_QObliqueEig_QueryModel

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Corollary 18** (Riccati equation; arXiv:2609.40254v1, p. 36), in the known-bounds algorithm
reading (p. 20). There are absolute constants `C > 0`, `k ∈ ℕ` such that for every `N`, oracle
ancilla register and known bounds `α_J > 0`, `c ≥ 1`, `δ > 0`, `β ≥ ‖Π_in‖`, `σ > 0`, `ε > 0`, a fixed
algorithm with at most `C (c² α_J β²/(σδ)) log^k(2 + c α_J β/(σδε))` queries (116) and normalization
factor `α_X ≤ C cβ/σ` (115) works for all `P, Q, R ∈ ℂ^{N×N}` with `Q, R` Hermitian: with the
Hamiltonian matrix `J = [[P, −Q], [−R, −P†]]`, `Π_in = [Π₁ Π₂]` its projector onto the antistable
(right-half-plane) invariant subspace, `‖Π_in‖ ≤ β`, `σ ≤ Sval_min(Π₂)`, and compressions `J_in`,
`J_out` admitting spectral sets with constant `c` satisfying (107) with `α_J`, it block encodes, from
every exact block encoding of `J/α_J`, the matrix `X = −Π₂⁺Π₁` (the stabilizing solution of
`XQX − XP − P†X − R = 0` [35]) with normalization `α_X` and accuracy `ε` (the output block is read on
the first `N` system coordinates). -/
theorem corollary_18 :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αJ c δ β σ ε : ℝ),
        0 < αJ → 1 ≤ c → 0 < δ → 0 < β → 0 < σ → 0 < ε →
        ∃ (alg : QueryAlg Anc (Fin N ⊕ Fin N) 1) (αout : ℝ),
          (alg.q : ℝ) ≤ C * ((c ^ 2 * αJ * β ^ 2 / (σ * δ)) *
            Real.log (2 + c * αJ * β / (σ * δ * ε)) ^ k) ∧
          αout ≤ C * (c * β / σ) ∧
          ∀ P Q R : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → R.IsHermitian →
            specNorm (spectralProj (hamiltonianMatrix P Q R) rhp) ≤ β →
            IsSvalLowerBound σ (colBlock2 (spectralProj (hamiltonianMatrix P Q R) rhp)) →
            (∃ Kin Kout : Set ℂ, HasSpectralSets (hamiltonianMatrix P Q R) (spectralProj (hamiltonianMatrix P Q R) rhp) Kin Kout c ∧
              HalfPlaneSets Kin Kout δ αJ) →
            ∀ O : Matrix (Anc × (Fin N ⊕ Fin N)) (Anc × (Fin N ⊕ Fin N)) ℂ,
              IsBlockEnc O a₀ αJ 0 (hamiltonianMatrix P Q R) →
              alg.Encodes (fun _ => O) a₀ Sum.inl αout ε (riccatiSol (spectralProj (hamiltonianMatrix P Q R) rhp)) := by sorry

end QObliqueEig
