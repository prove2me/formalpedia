-- Prove2me | Theorems.hex_f5.hex_41.Thm_SutterCapApprox_theorem_3_16
-- name    : SutterCapApprox.theorem_3_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:36.500634+00:00
-- url     : https://prove2.me/theorems/f541c96d-940b-5de6-a9a2-c7e57f97b5c8
-- title:
--   Theorem 3.16 (corrected: interval alphabet; typos $n\to k$, $\lambda_k\to\lambda_m$): $\varepsilon$-solution for continuous input after $O(\varepsilon^{-1}\sqrt{\log\varepsilon^{-1}})$ iterations
-- statement:
--   Let $0\le a<b$, $R=[a,b]$, $\upsilon=b-a$, $M\ge1$, $x\mapsto\rho_x$ a map from $R$ to the density matrices on $\mathbb C^M$, $L$-Lipschitz in trace norm, with $\gamma=\min_R\min\operatorname{spec}\rho_x>0$ (Assumptions 3.6, 3.9(ii)), $D_1:=\frac12(M\log(\gamma^{-1}\vee e))^2$, and $\lambda_0\in H^M$. Let $\alpha:=2(T_1+T_2+1)$ with $T_1,T_2$ as in Lemma 3.11. Given a precision $\varepsilon\in(0,\alpha/4)$, set $\nu=\frac{\varepsilon/\alpha}{\log(\alpha/\varepsilon)}$ and take $k\ge\frac1\varepsilon\sqrt{16D_1\alpha}\sqrt{\log(\varepsilon^{-1})+\log(\alpha)+\frac12}$ iterations of Algorithm 1 run on (34). Then
--   $$\hat\lambda=y_k\in\Lambda\qquad\text{and}\qquad\hat p=\sum_{i=0}^k\frac{2(i+1)}{(k+1)(k+2)}p^{\lambda_i}_\nu\in D(R)\tag{35}$$
--   are approximate solutions to (24) and (23): $0\le F(\hat\lambda)+G(\hat\lambda)-I(\hat p,\rho)\le\varepsilon$ (36). This holds (a) with an input constraint given by an $L_s$-Lipschitz cost $s$ (Assumption 3.9(i)) with $\min_Rs<S<\max_Rs$, and (b) without an input constraint ($T_1=L_f\upsilon$, $T_2=0$).
--
--   Differences from the source:
--   - correction: R a compact subset of ℝ_{≥0} (p. 10) → R = [a, b] with 0 ≤ a < b, υ = b − a; reason: Lemma 3.11's ι is built from densities concentrated on a short interval around a maximizer of f_λ, which needs an interval; with Leb(R) = 0 there are no densities (D(R) = ∅) and (22)-(29) are void. Excluded cases: compact R of measure zero or with gaps
--   - correction: p̂ = ∑_{i=0}^{n} (2(i+1)/((k+1)(k+2))) p^{λᵢ}_ν (35) → upper limit k; reason: typo: n is undefined in Theorem 3.16; the weights 2(i+1)/((k+1)(k+2)) sum to 1 exactly over i = 0, …, k, as in (15)
--   - correction: Algorithm 1, Step 2: y_m = π_Λ(−(1/L_ν)(∇F(λ_m) + ∇G_ν(λ_m)) + λ_k) → y_m = π_Λ(−(1/L_ν)(∇F(λ_m) + ∇G_ν(λ_m)) + λ_m); reason: typo: k is the total number of iterations, not yet computed at step m; Nesterov's scheme [6] takes the gradient step from the current point
--   - reading: Section 3 with input constraint (18) (and Remarks 3.12, 3.17 without one); T₁, T₂ of Lemma 3.11 → two clauses: (a) a Lipschitz cost s with min_R s < S < max_R s (so s̲ < 0 < s̄ and T₁, T₂ are finite) and T₁, T₂ of Lemma 3.11; (b) no constraint (s = 0, S = 0) with T₁ = L_f υ, T₂ = 0 as in (43); reason: T₁, T₂ divide by −s̲ and s̄, which must be nonzero; (43) gives the unconstrained values
--   - encoding: 'Algorithm 1 requires O((1/ε)√log(ε⁻¹)) iterations' → not stated separately; reason: the asymptotic reading of the explicit bound on k, which is stated
--   - reading: 'Choose some λ_0 ∈ H^M' → the statement holds for every Hermitian starting point λ_0; reason: as printed; Nesterov's analysis [6] starts at the prox-center λ_0 = 0 (see MODERATION_NOTES)
--   - encoding: p^λ_ν, 'the analytical solution in (28)' → a maximizer of (27) chosen by Classical.epsilon; reason: under the hypotheses the maximizer exists and is unique up to null sets (Proposition 3.15), and the integrals using it do not depend on the representative
--   - encoding: G_ν(λ) = max over p ∈ D(R) with ⟨p, s⟩ = S (27) → supremum over those densities with p log p integrable on R; reason: a density with ∫ p log p = +∞ has h(p) = −∞ and never attains the maximum; Lean's integral of a non-integrable function is 0
--   - encoding: υ = ∫_R dx → b − a; reason: Lebesgue measure of [a, b]
--   - encoding: Assumption 3.2 on s → not stated; reason: implied by Assumption 3.9(i): a Lipschitz s on compact R is continuous, hence bounded below and lower semicontinuous, and K = (min_R s)·1 works in finite dimension
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Theorem 3.16, p. 14

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Theorem 3.16, arXiv:1407.8202v1, p. 14. Let `α := 2(T₁ + T₂ + 1)` with `T₁`, `T₂` as in
Lemma 3.11. Given a precision `ε ∈ (0, α/4)`, set `ν = (ε/α)/log(α/ε)` and take
`k ≥ (1/ε) √(16 D₁ α) √(log(ε⁻¹) + log(α) + ½)` iterations, `D₁ = ½ (M log(γ⁻¹ ∨ e))²`. Then
Algorithm 1 run on (34) gives `λ̂ = y_k ∈ Λ` and
`p̂ = ∑_{i=0}^k (2(i+1)/((k+1)(k+2))) p^{λᵢ}_ν ∈ D(R)` (35) with
`0 ≤ F(λ̂) + G(λ̂) − I(p̂, ρ) ≤ ε` (36). Both cases of Lemma 3.11: (a) with an input constraint,
`min_R s < S < max_R s`; (b) without one (`s = 0`, `S = 0`, `T₁ = L_f υ`, `T₂ = 0`). -/
theorem theorem_3_16 {M : ℕ} (hM : 1 ≤ M) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ Set.Icc a b, SuperaddPerm.IsDensity (ρ x))
    (hγ : 0 < gammaR ρ (Set.Icc a b)) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x1 ∈ Set.Icc a b, ∀ x2 ∈ Set.Icc a b,
      SuperaddPerm.traceNorm (ρ x1 - ρ x2) ≤ L * |x1 - x2|)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (hlam0 : lam0.IsHermitian) :
    let R := Set.Icc a b
    let r := lamRadius M (gammaR ρ R)
    let D1 := r ^ 2 / 2
    let Lf := lipF M (gammaR ρ R) L
    let υ := b - a
    let claim : (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop := fun s S T1 T2 =>
      let α := 2 * (T1 + T2 + 1)
      ∀ ε : ℝ, 0 < ε → ε < α / 4 →
        let ν := (ε / α) / Real.logb 2 (α / ε)
        ∀ k : ℕ, (1 / ε) * Real.sqrt (16 * D1 * α) *
            Real.sqrt (Real.logb 2 ε⁻¹ + Real.logb 2 α + 1 / 2) ≤ (k : ℝ) →
          let lamHat := contLamHat ρ R s S ν r lam0 k
          let pHat := contPHat ρ R s S ν r lam0 k
          lamHat ∈ LamBall M r ∧ IsDensityOn R pHat ∧
            0 ≤ Fdual lamHat + Gcont ρ R s S lamHat - holevoDens ρ R pHat ∧
            Fdual lamHat + Gcont ρ R s S lamHat - holevoDens ρ R pHat ≤ ε
    (∀ (s : ℝ → ℝ) (Ls S : ℝ), 0 ≤ Ls →
      (∀ x1 ∈ R, ∀ x2 ∈ R, |s x1 - s x2| ≤ Ls * |x1 - x2|) →
      sMinOn s R < S → S < sMaxOn s R →
      claim s S (T1con Lf Ls υ (-S + sMinOn s R) (-S + sMaxOn s R))
        (T2con Ls υ (-S + sMinOn s R) (-S + sMaxOn s R))) ∧
    claim (fun _ => 0) 0 (Lf * υ) 0 := by sorry

end SutterCapApprox
