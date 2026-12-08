-- Prove2me | Theorems.hex_e0.hex_a2.Thm_LoeffenRenaud2010_main_results
-- name    : LoeffenRenaud2010.main_results
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:10:57.40471+00:00
-- url     : https://prove2.me/theorems/e0a2adb3-ac5d-56f1-8a11-761faa19f33d
-- title:
--   Complete numbered results and explicit extensions of Loeffen and Renaud (2010)
-- statement:
--   The following independently quantified assertions hold.
--
--   **Theorem 1.1: barrier or immediate-liquidation optimality.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Let $S\in\mathbb R$ and $0<K\le1$. Assume the tail $T(x)=\nu((-\infty,-x))$ is log-convex on $(0,\infty)$, allowing the identically zero tail. For ordinary admissible strategies, the dividend process is adapted, nondecreasing, left-continuous and initially zero. Right-jump payments cannot exceed reserves before ruin or at time zero; no dividend is paid at a strictly positive ruin time. Ruin is the first time the controlled surplus is strictly negative, interpreted as an infimum. The terminal reserve is the post-payment reserve at finite ruin. The value is expected discounted dividends on $[0,\tau)\cup\{0\}$ plus the discounted terminal payoff $S+KU_\tau$, zero terminal payoff at infinite ruin, in the extended reals. A separate immediate liquidation action pays $x+S$ at initial reserve $x\ge0$. The optimal value is the supremum over ordinary admissible strategies and this action. In the finite-mean case put $m=\psi'(0+)$. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. Then: (i) If the large-jump first moment is finite and either $\sigma>0$, the jump intensity is infinite, or the jump intensity is finite with bounded-variation premium rate $c\ge K\int_{(-\infty,0)}(-y)\nu(dy)+Sq$, $b^*$ is the greatest element of $B$, and the barrier at $b^*$ is admissible and optimal for every $x\ge0$. (ii) If the first moment is finite, $\sigma=0$, the jump intensity is finite and $c<K\int_{(-\infty,0)}(-y)\nu(dy)+Sq$, immediate liquidation is optimal for every $x\ge0$. (iii) If the large-jump first moment is infinite, immediate liquidation is optimal for every $x\ge0$.
--
--   **Theorem 1.2: log-convex scale derivative from log-convex jump tail.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume the tail $T(x)=\nu((-\infty,-x))$ is log-convex on $(0,\infty)$, allowing the identically zero tail. For every $q\ge0$ and every $q$-scale function $W$, $W$ is continuously differentiable on $(0,\infty)$ and $W'$ is log-convex there. Log-convexity means either identically zero on the positive half-line or strictly positive with convex logarithm.
--
--   **Lemma 2.1: log-convex discrete renewal sequence.**
--
--   Let $(f_n)_{n\ge1}$ be a nonnegative log-convex sequence, so $f_n\ge0$ and $f_{n+1}^2\le f_nf_{n+2}$ for every $n\ge1$, with $f_0=0$. Let $(u_n)_{n\ge0}$ satisfy $u_0=1$ and $u_n=\sum_{k=1}^n u_{n-k}f_k$ for $n\ge1$. Then $u_n\ge0$ and $u_{n+1}^2\le u_nu_{n+2}$ for every $n\ge0$.
--
--   **Lemma 2.2: log-convex continuous renewal density.**
--
--   Let $f$ be a bounded nonnegative log-convex function on $(0,\infty)$, measurable when extended by zero, such that $\int_0^\infty e^{-\lambda x}f(x)\,dx<\infty$ for all sufficiently large $\lambda$. For $x\ge0$ define $R_0(x)=1$ and recursively $R_{n+1}(x)=\int_0^x R_n(x-y)f(y)\,dy$, extending all $R_n$ by zero below zero. Then the renewal series $\sum_{n=0}^\infty R_n(x)$ converges for every $x\ge0$. There exists a nonnegative log-convex function $z$, integrable on each $[0,x]$, such that $\sum_{n=0}^\infty R_n(x)=1+\int_0^x z(s)\,ds$ for every $x\ge0$.
--
--   **Lemma 2.3: log-convex derivatives, increments and pointwise limits.**
--
--   (i) For any differentiable function $f$ on $(0,\infty)$, $f'$ is log-convex if and only if $x\mapsto f(x+h)-f(x)$ is log-convex on $(0,\infty)$ for every $h>0$. (ii) If differentiable functions $g_n$ on $(0,\infty)$ converge pointwise to a differentiable function $f$, and each $g_n'$ is log-convex, then $f'$ is log-convex.
--
--   **Lemma 3.1: finiteness of discounted deficits at ruin.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. For every initial reserve $x\ge0$, the discounted surplus at ruin of the uncontrolled process, set equal to zero if ruin never occurs, is integrable. For every $0\le x\le b$, the corresponding discounted terminal reserve of the barrier strategy at level $b$ is also integrable.
--
--   **Lemma 3.2: affine-penalty barrier valuation.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $S\in\mathbb R$ and $0<K\le1$. For ordinary admissible strategies, the dividend process is adapted, nondecreasing, left-continuous and initially zero. Right-jump payments cannot exceed reserves before ruin or at time zero; no dividend is paid at a strictly positive ruin time. Ruin is the first time the controlled surplus is strictly negative, interpreted as an infimum. The terminal reserve is the post-payment reserve at finite ruin. The value is expected discounted dividends on $[0,\tau)\cup\{0\}$ plus the discounted terminal payoff $S+KU_\tau$, zero terminal payoff at infinite ruin, in the extended reals. A separate immediate liquidation action pays $x+S$ at initial reserve $x\ge0$. The optimal value is the supremum over ordinary admissible strategies and this action. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. Write $H(x)=S+\int_0^x A(y)\,dy$ for $x\ge0$ and $H(x)=S+Kx$ for $x<0$. The candidate barrier value at level $b$ is $H(x)+F(b)W(x)$ on $0\le x\le b$, extended by $x-b+H(b)+F(b)W(b)$ above $b$ and by $S+Kx$ below zero. For every $b\ge0$ and $x\ge0$, the barrier strategy is admissible and its value equals the stated candidate barrier value.
--
--   **Lemma 4.1: finite greatest maximiser of the barrier coefficient.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $S\in\mathbb R$ and $0<K\le1$. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. The function $F$ is not nondecreasing on any interval $(R,\infty)$ with $R>0$. The set $B$ has greatest element $b^*$.
--
--   **Lemma 4.2: unimodality of the barrier coefficient.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $S\in\mathbb R$ and $0<K\le1$. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. If $W'$ is log-convex on $(0,\infty)$, then $B$ has greatest element $b^*$. There exists $a\ge0$ such that $F$ is nondecreasing on $(0,a)$ and nonincreasing on $(a,\infty)$. In particular $F$ is nonincreasing on $(b^*,\infty)$.
--
--   **Lemma 5.1: affine-penalty verification with locally Lipschitz derivative.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$. Let $S\in\mathbb R$ and $0<K\le1$. For ordinary admissible strategies, the dividend process is adapted, nondecreasing, left-continuous and initially zero. Right-jump payments cannot exceed reserves before ruin or at time zero; no dividend is paid at a strictly positive ruin time. Ruin is the first time the controlled surplus is strictly negative, interpreted as an infimum. The terminal reserve is the post-payment reserve at finite ruin. The value is expected discounted dividends on $[0,\tau)\cup\{0\}$ plus the discounted terminal payoff $S+KU_\tau$, zero terminal payoff at infinite ruin, in the extended reals. A separate immediate liquidation action pays $x+S$ at initial reserve $x\ge0$. The optimal value is the supremum over ordinary admissible strategies and this action. Let $(D_x)_{x\ge0}$ be a family of ordinary admissible strategies whose finite values are $v(x)$. Extend $v(x)=S+Kx$ below zero. Assume $v$ is continuous on $[0,\infty)$, continuously differentiable on $(0,\infty)$, with locally Lipschitz derivative there (equivalently, locally absolutely continuous derivative with essentially bounded density on compact positive intervals). Suppose $v(0)\ge S$ and, for every $x>0$, $v'(x)\ge1$, the positive part of the compensated jump integral is finite and $\Gamma v(x)\le qv(x)$, where $\Gamma$ uses the signed extended-real jump integral and the ordinary second derivative wherever it exists. Then for every $x\ge0$, the optimal value equals $v(x)$.
--
--   **Lemma 5.2: harmonicity of scale function and affine-penalty base.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $S\in\mathbb R$ and $0<K\le1$. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. Write $H(x)=S+\int_0^x A(y)\,dy$ for $x\ge0$ and $H(x)=S+Kx$ for $x<0$. The candidate barrier value at level $b$ is $H(x)+F(b)W(x)$ on $0\le x\le b$, extended by $x-b+H(b)+F(b)W(b)$ above $b$ and by $S+Kx$ below zero. Suppose $W'$ is locally absolutely continuous with an essentially bounded density on every compact positive interval, equivalently locally Lipschitz. Then for every $x>0$, both compensated generator integrals are absolutely integrable, and $(\Gamma-q)W(x)=0$ and $(\Gamma-q)H(x)=0$.
--
--   **Appendix: discounted uncontrolled deficit identity and vanishing limit.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $\phi=\Phi(q)>0$ be the largest nonnegative solution of $\psi(\phi)=q$, and let $d_q(x)$ be the expected discounted surplus at uncontrolled ruin, with zero contribution at infinite ruin. For every $x\ge0$, $$d_q(x)=x-m\int_0^x W(z)\,dz+q\int_0^x\int_0^z W(y)\,dy\,dz-\frac{q-\phi m}{\phi^2}W(x).$$ Moreover $d_q(x)\to0$ as $x\to\infty$.
--
--   **Section 1.3: log-convex tail with a non-log-convex jump density.**
--
--   For $0<\lambda<1$ put $a=1/(1-\lambda)$ and define $T(x)=e^{2-x}$ for $0<x<a$ and $T(x)=e^{1-\lambda x}$ for $x\ge a$. Define $p(x)=e^{2-x}$ for $0<x<a$ and $p(x)=\lambda e^{1-\lambda x}$ for $x\ge a$. Let $\nu$ be the measure on negative jump sizes with density $p(-y)$ for $y<0$ and zero elsewhere. Then $\nu$ is a Lévy measure supported on the negative half-line, its tail equals $T$ at every positive argument, and $T$ is log-convex. There is no measurable nonnegative log-convex version of the density in positive jump-magnitude coordinates.
-- source:
--   Original derived conjunction of all eleven numbered results, the appendix discounted-deficit identity and the explicit tail example. Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.main_results :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)),
      (LoeffenRenaud2010.finiteMean X.ν →
      (0 < X.σ ∨ X.ν (Iio (0 : ℝ)) = ⊤ ∨
        (X.ν (Iio (0 : ℝ)) < ⊤ ∧
          K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q ≤ X.drift)) →
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) ∧
        LoeffenRenaud2010.barrierOptimal X q S K (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K)) ∧
    (LoeffenRenaud2010.finiteMean X.ν → X.σ = 0 →
      X.ν (Iio (0 : ℝ)) < ⊤ →
      X.drift < K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q →
      LoeffenRenaud2010.runOptimal X q S K) ∧
    (¬ LoeffenRenaud2010.finiteMean X.ν → LoeffenRenaud2010.runOptimal X q S K)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)),
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      LoeffenRenaud2010.LogConvex (deriv W)) ∧
  (∀ (f u : ℕ → ℝ) (h0 : f 0 = 0)
    (hf : LoeffenRenaud2010.LogConvexSeq f 1)
    (hu0 : u 0 = 1)
    (hu : ∀ n : ℕ, 0 < n →
      u n = ∑ k ∈ Finset.Icc 1 n, u (n-k) * f k),
      LoeffenRenaud2010.LogConvexSeq u 0) ∧
  (∀ (f : ℝ → ℝ)
    (hmeas : Measurable (fun x : ℝ => if 0 < x then f x else 0))
    (hLC : LoeffenRenaud2010.LogConvex f)
    (hbound : ∃ M : ℝ, ∀ x > (0 : ℝ), f x ≤ M)
    (hLaplace : ∃ l₀ : ℝ, ∀ l > l₀,
      IntegrableOn (fun x => Real.exp (-l*x) * f x) (Ioi 0)),
      ∃ z : ℝ → ℝ, LoeffenRenaud2010.LogConvex z ∧
      (∀ x ≥ (0 : ℝ),
        Summable (fun n : ℕ => LoeffenRenaud2010.renewalPower f n x) ∧
        IntervalIntegrable z volume 0 x ∧
        (∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x) =
          1 + ∫ s in (0 : ℝ)..x, z s)) ∧
  ((∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioi 0) →
      (LoeffenRenaud2010.LogConvex (deriv f) ↔
        ∀ h > (0 : ℝ), LoeffenRenaud2010.LogConvex (fun x => f (x+h)-f x))) ∧
    (∀ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ),
      DifferentiableOn ℝ f (Ioi 0) →
      (∀ n, DifferentiableOn ℝ (g n) (Ioi 0)) →
      (∀ x > (0 : ℝ), Tendsto (fun n => g n x) atTop (𝓝 (f x))) →
      (∀ n, LoeffenRenaud2010.LogConvex (deriv (g n))) →
      LoeffenRenaud2010.LogConvex (deriv f))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν),
      (∀ x ≥ (0 : ℝ),
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1
        (fun _ _ => 0)) P) ∧
    (∀ b x : ℝ, 0 ≤ x → x ≤ b →
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1
        (barrierStrategy X x b)) P)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1),
      ∀ b x : ℝ, 0 ≤ b → 0 ≤ x →
      LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
      LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1),
      (∀ R > (0 : ℝ), ¬ MonotoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi R)) ∧
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (deriv W)),
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) ∧
      (∃ a : ℝ, 0 ≤ a ∧ MonotoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioo 0 a) ∧
        AntitoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi a)) ∧
      AntitoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (hadm : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.admissible X x (D x))
    (hv : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.strategyValue X q x S K (D x) = (v x : EReal))
    (hneg : ∀ x < (0 : ℝ), v x = S+K*x)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (hzero : S ≤ v 0)
    (hHJB : ∀ x > (0 : ℝ), 1 ≤ deriv v x ∧
      LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ)),
      ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.valueFunction X q x S K = (v x : EReal)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative W),
      ∀ x > (0 : ℝ), X.GeneratorIntegrable W x ∧
      X.generator W x - q*W x = 0 ∧
      X.GeneratorIntegrable (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x ∧
      X.generator (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x - q*(LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x = 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (φ : ℝ) (hφ : 0 < φ)
    (hroot : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ),
      (∀ x ≥ (0 : ℝ),
      (∫ ω, LoeffenRenaud2010.discountedTerminal X q x 0 1
        (fun _ _ => 0) ω ∂P) =
      x - (LoeffenRenaud2010.meanRate X) * LoeffenRenaud2010.integratedScale W x +
        q * (∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z) -
        (q-φ*(LoeffenRenaud2010.meanRate X))/φ^2 * W x) ∧
    Tendsto (fun x : ℝ => ∫ ω,
      LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) ω ∂P)
        atTop (𝓝 0)) ∧
  (∀ l : ℝ, 0 < l → l < 1 →
      let a := 1/(1-l)
      let T := fun x : ℝ => if x < a then Real.exp (2-x) else Real.exp (1-l*x)
      let p := fun x : ℝ => if x < a then Real.exp (2-x) else l*Real.exp (1-l*x)
      let ν := volume.withDensity (fun y : ℝ => if y < 0 then ENNReal.ofReal (p (-y)) else 0)
      LoeffenRenaud2010.LogConvex T ∧
      (∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν) < ⊤ ∧
      ν (Ici (0 : ℝ)) = 0 ∧
      (∀ x > (0 : ℝ), LoeffenRenaud2010.jumpTail ν x = T x) ∧
      ¬ (∃ g : ℝ → ℝ, LoeffenRenaud2010.LogConvex g ∧
        Measurable (fun y : ℝ => if 0 < y then g y else 0) ∧
        ν = volume.withDensity (fun y : ℝ => if y < 0 then ENNReal.ofReal (g (-y)) else 0))) := by sorry
