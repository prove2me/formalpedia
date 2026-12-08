-- Prove2me | Theorems.hex_ef.hex_3d.Thm_MFIrrev_Equilibrium_verif_finite_ge_barrier
-- name    : MFIrrev.Equilibrium.verif_finite_ge_barrier
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T17:59:21.979503+00:00
-- url     : https://prove2.me/theorems/ef3de6a3-fe5c-5da7-a654-eb940eee24f5
-- title:
--   Finite-horizon verification lower bound for the reflection policy
-- statement:
--   Work in the regime-switching setting of Section 2 with $\delta,\rho,c,\kappa,\sigma_j,\varphi_j,\zeta_j>0$, $p_j\in(0,1)$ and capacities $Q_j>0$, and write $\eta_j=\eta_j(Q)$. Let $a_1,a_2>0$ and let $w(\cdot,j)\in C^2([0,\infty))$ satisfy the following conditions:
--
--   1. quadratic growth: $|w(y,j)|\le K(1+y^2)$ for some $K>0$;
--   2. $w_y(y,j)\le\kappa$ for all $y>0$, with equality for $0<y\le a_j$;
--   3. the HJB equation $(\mathcal L-\rho)w(y,j)+\eta_jy-cy^2=0$ for $y\ge a_j$.
--
--   Let $I^\star$ be the reflection policy at the barrier $a$,
--
--   $$I^\star_t=\max\Big\{0,\ \sup_{0\le s\le t}\log\frac{a_{\varepsilon_s}}{Y_s}\Big\},$$
--
--   where $Y$ is the uncontrolled state started at $x>0$, and assume that $I^\star$ is admissible from $(x,i)$. Then for every horizon $T\ge0$,
--
--   $$w(x,i)\le E_i\Big[e^{-\rho T}w(X^\star_T,\varepsilon_T)+\int_0^Te^{-\rho t}\big(\eta_{\varepsilon_t}X^\star_t-c(X^\star_t)^2\big)\,dt-\kappa\int_{[0,T]}e^{-\rho t}Y_t\,de^{I^\star_t}\Big],$$
--
--   where $X^\star=Ye^{I^\star}$, $E_i$ is the expectation conditional on $\varepsilon_0=i$, and the last integral runs against the Lebesgue–Stieltjes measure of $t\mapsto e^{I^\star_t}$, including the initial jump at time $0$.
--
--   This is the lower half of the finite-horizon identity $J_T(I^\star)=w$ in the verification theorem. Two features of the reflection policy are used: it acts only when the state sits on the barrier, where $w_y=\kappa$, and its state never leaves the waiting region, where the HJB equation holds.
--
--   **Formalization Note** The reflection policy is `barrier m S a x`, the Stieltjes measure is `expMeasure`, and the conditional expectation is the Bochner integral with respect to `Pcond P S i`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: Itô–Meyer expansion of e^{-ρt}w(X^⋆_t, ε_t) with (A.5)–(A.7); the reflection policy pays only where w_y = κ; finite horizon T

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem verif_finite_ge_barrier (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hS : IsSetting m P S) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (hI : IsAdmissible m P S x i (barrier m S a x)) (T : ℝ≥0) :
    w x i ≤
    ∫ ω, (Real.exp (-m.ρ * T) * w (X m S x (barrier m S a x) T ω) (S.ε T ω)
        + (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x (barrier m S a x) t.toNNReal ω - m.c * X m S x (barrier m S a x) t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure (barrier m S a x) ω)).toReal)
      ∂(Pcond P S i) := by sorry
end MFIrrev.Equilibrium
