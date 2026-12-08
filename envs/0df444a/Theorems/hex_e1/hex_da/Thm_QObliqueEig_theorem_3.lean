-- Prove2me | Theorems.hex_e1.hex_da.Thm_QObliqueEig_theorem_3
-- name    : QObliqueEig.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:05.155161+00:00
-- url     : https://prove2.me/theorems/e1daf250-761f-5827-95a5-a9e2e0257d95
-- title:
--   Theorem 3 — quantum oblique eigenprojection for general regions through an analytic separating map
-- statement:
--   There is an absolute constant $C>0$ such that for every $N$, every oracle ancilla register, all known bounds $\alpha_{f(A)}>0$, $c\ge1$, $\delta_f>0$, $\beta>0$ and every $\varepsilon>0$ there is a fixed query algorithm with at most $C\,\frac{c\alpha_{f(A)}\beta}{\delta_f}\log(2+\frac{c\beta}{\varepsilon})\log(2+\frac1\varepsilon)$ queries (100) and normalization factor $\alpha_\Pi\le Cc\beta$ (99) such that: for every square matrix $A$, every split $\mathrm{Spec}_{\rm in}\subseteq\mathrm{Spec}(A)$ enclosed by a closed curve $\gamma$ (winding number $1$ about $\mathrm{Spec}_{\rm in}$, $0$ about $\mathrm{Spec}_{\rm out}$), with Riesz projector $\Pi_{\rm in}$ (97), $\|\Pi_{\rm in}\|\le\beta$, every analytic separating map $f$ (96), whenever the compressions $A_{\rm in}$, $A_{\rm out}$ admit spectral sets $\mathcal K_{\rm in}$, $\mathcal K_{\rm out}$ with constant $c$ and $f$ is analytic on a neighbourhood of $\mathcal K_{\rm in}\cup\mathcal K_{\rm out}$ with $\max_{\mathcal K_{\rm in}}|f|\le1-\delta_f$ and $\min_{\mathcal K_{\rm out}}|f|\ge1+\delta_f$ (98), the algorithm block encodes $\Pi_{\rm in}$ with normalization $\alpha_\Pi$ and accuracy $\varepsilon$ from every exact block encoding of $f(A)/\alpha_{f(A)}$. In particular this holds (1) with $c=1+\sqrt2$, $\mathcal K_{\rm in}=\mathcal W(A_{\rm in})$, $\mathcal K_{\rm out}=\mathcal W(A_{\rm out})$; (2) with $c=\kappa_V$ (48), $\mathcal K_{\rm in}=\mathrm{Spec}(A_{\rm in})$, $\mathcal K_{\rm out}=\mathrm{Spec}(A_{\rm out})$, for diagonalizable compressions.
--
--   Differences from the source:
--   - reading: "the two-sided block preconditioning of Theorem 2 applied to f(A)" block encodes the target with the stated normalization and O(·) queries → there is an absolute constant C > 0, quantified before the dimension N, the oracle ancilla register and every bound, such that for all known bounds there EXISTS a fixed QueryAlg (its workspace and unitaries depend only on N, the oracle ancilla and the bounds, never on the input matrix or the oracle) whose query count is at most C × the printed cost and whose normalization factor is at most C × the printed normalization, and which block encodes the target for every admissible input matrix and every exact block encoding of it; reason: complexity convention on p. 20 ("the parameters are known bounds … the algorithms use these bounds to choose their internal parameters"); the specific circuit is the proof witness, since its inversion step (Lemma 4, quoted from [14, 28]) is itself existential; quantifying C first keeps O(·) uniform
--   - reading: ‖Π_in‖, α_{f(A)}, c, δ_f (and κ_V in clause 2) → known bounds: β ≥ ‖Π_in‖ replaces ‖Π_in‖ in the costs, and the cost/normalization parameters are the given bounds; reason: p. 20: "the stated costs hold with the bounds in place of the exact values"
--   - reading: log x (and polylog x) in the query counts → Real.log (2 + x) (polylog x := (Real.log (2 + x))^k with an absolute exponent k quantified with C); reason: keeps every bound positive for all ε > 0 and all parameter values; the same asymptotics as ε → 0
--   - encoding: queries to the block encoding → query gates between fixed unitaries, each the oracle or its adjoint, controlled on chosen workspace basis states (QueryAlg.run); the query count is the number of query gates; reason: Lemma 5 (p. 21) uses the controlled block encoding and its inverse; an uncontrolled query is the case ctrl ≡ true
--   - encoding: block encoding of X/α with normalization factor α and accuracy ε → IsBlockEnc / QueryAlg.Encodes: ‖α (⟨0|⊗I)U(|0⟩⊗I) − X‖ ≤ ε in spectral norm; the input oracle is exact (ε = 0); reason: definition on pp. 5–6 and 20
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: g(B) for g analytic on a neighbourhood of K → holomorphic functional calculus by Hermite interpolation (holCalc/matFun/endFun); reason: for g analytic on an open set containing the spectrum this is the Riesz–Dunford value g(B) of p. 11 and p. 31
--   - generalization: a closed curve C traversed counterclockwise (regularity left implicit, piecewise smooth) → a closed curve γ : [0,1] → ℂ that is Lipschitz on [0,1] (IsLoop); reason: every piecewise C¹ closed curve is Lipschitz, so the statement specializes to the source; Cauchy theory holds for rectifiable curves
--   - reading: C encloses Spec_in(A) and excludes Spec_out(A) → winding number 1 about every point of Spec_in and 0 about every point of Spec_out = Spec(A) \ Spec_in, γ avoiding Spec(A); reason: the proof of Lemma 1 (36) uses exactly these winding numbers ("for k = 0 the integral is the winding number of C about λ")
--   - encoding: a region whose boundary is the separating curve C; max/min of |f| over K_in, K_out → EnclosesSplit A Spec_in γ and MapGap (pointwise bounds on K_in, K_out; f analytic on an open set containing K_in ∪ K_out); reason: same conditions
--   - encoding: κ_V (48) with diagonalizable blocks → BlocksDiag A Π κ with a known bound κ ≥ 1; reason: taking κ := κ_V gives the source; κ_V ≥ 1 whenever N ≥ 1
--   - reading: δ_f (no range stated) → δ_f > 0 with no upper bound; reason: δ_f ≥ 2 forces K_in = ∅, a case the statement covers
-- source:
--   arXiv:2609.40254v1, Theorem 3, p. 31

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
import Definitions.hex_2c.hex_83.Def_QObliqueEig_QueryModel

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Theorem 3** (Quantum oblique eigenprojection for general regions; arXiv:2609.40254v1, p. 31),
in the known-bounds algorithm reading (p. 20). There is an absolute constant `C > 0` such that for
every `N`, every oracle ancilla register and all known bounds `α_{f(A)} > 0`, `c ≥ 1`, `δ_f > 0`,
`β > 0` (an upper bound on `‖Π_in‖`) and `ε > 0`, there is a fixed query algorithm with at most
`C (c α_{f(A)} β/δ_f) log(2 + cβ/ε) log(2 + 1/ε)` queries (100) and normalization factor
`α_Π ≤ C cβ` (99) such that: for every square matrix `A`, every split `Spec_in ⊆ Spec(A)` enclosed
by a closed curve `γ` (winding number `1` about `Spec_in`, `0` about `Spec_out`; `Π_in` the Riesz
projector (97) of the region bounded by `γ`, `‖Π_in‖ ≤ β`), every analytic separating map `f` (96),
whenever `A_in`, `A_out` (on `H_in`, `H_out`) admit spectral sets `K_in`, `K_out` with constant `c` and
`f` is analytic near `K_in ∪ K_out` with `max_{K_in} |f| ≤ 1 − δ_f`, `min_{K_out} |f| ≥ 1 + δ_f` (98),
and for every exact block encoding of `f(A)/α_{f(A)}` (`f(A)` the holomorphic functional calculus),
the algorithm block encodes `Π_in` with normalization `α_Π` and accuracy `ε`. In particular this holds
1. with `c = 1 + √2`, `K_in = W(A_in)`, `K_out = W(A_out)` (numerical ranges);
2. with `c = κ_V` (48), `K_in = Spec(A_in)`, `K_out = Spec(A_out)` (diagonalizable blocks). -/
theorem theorem_3 :
    ∃ C : ℝ, 0 < C ∧
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αf c δf β ε : ℝ),
      0 < αf → 1 ≤ c → 0 < δf → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * (c * αf * β / δf) * Real.log (2 + c * β / ε) * Real.log (2 + 1 / ε) ∧
        αout ≤ C * (c * β) ∧
        ∀ (A : Matrix (Fin N) (Fin N) ℂ) (Sin : Set ℂ) (γ : ℝ → ℂ) (Uin Uout : Set ℂ) (f : ℂ → ℂ),
          EnclosesSplit A Sin γ → IsSeparatingMap A Sin Uin Uout f → specNorm (rieszCurve γ A) ≤ β →
          (∃ Kin Kout : Set ℂ, HasSpectralSets A (rieszCurve γ A) Kin Kout c ∧ MapGap f Kin Kout δf) →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αf 0 (matFun f A) →
            alg.Encodes (fun _ => O) a₀ id αout ε (rieszCurve γ A)) ∧
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αf δf β ε : ℝ),
      0 < αf → 0 < δf → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * ((1 + Real.sqrt 2) * αf * β / δf) * Real.log (2 + (1 + Real.sqrt 2) * β / ε) *
          Real.log (2 + 1 / ε) ∧
        αout ≤ C * ((1 + Real.sqrt 2) * β) ∧
        ∀ (A : Matrix (Fin N) (Fin N) ℂ) (Sin : Set ℂ) (γ : ℝ → ℂ) (Uin Uout : Set ℂ) (f : ℂ → ℂ),
          EnclosesSplit A Sin γ → IsSeparatingMap A Sin Uin Uout f → specNorm (rieszCurve γ A) ≤ β →
          MapGap f (numRangeIn A (rieszCurve γ A)) (numRangeOut A (rieszCurve γ A)) δf →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αf 0 (matFun f A) →
            alg.Encodes (fun _ => O) a₀ id αout ε (rieszCurve γ A)) ∧
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αf κ δf β ε : ℝ),
      0 < αf → 1 ≤ κ → 0 < δf → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * (κ * αf * β / δf) * Real.log (2 + κ * β / ε) * Real.log (2 + 1 / ε) ∧
        αout ≤ C * (κ * β) ∧
        ∀ (A : Matrix (Fin N) (Fin N) ℂ) (Sin : Set ℂ) (γ : ℝ → ℂ) (Uin Uout : Set ℂ) (f : ℂ → ℂ),
          EnclosesSplit A Sin γ → IsSeparatingMap A Sin Uin Uout f → specNorm (rieszCurve γ A) ≤ β →
          BlocksDiag A (rieszCurve γ A) κ → MapGap f (specIn A (rieszCurve γ A)) (specOut A (rieszCurve γ A)) δf →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αf 0 (matFun f A) →
            alg.Encodes (fun _ => O) a₀ id αout ε (rieszCurve γ A)) := by sorry

end QObliqueEig
