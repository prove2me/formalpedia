-- Prove2me | Theorems.hex_df.hex_cb.Thm_Chemotaxis_Paper1_exists_weightedMovingHeatFullGradientCandidate_natural_closed_window
-- name    : Chemotaxis.Paper1.exists_weightedMovingHeatFullGradientCandidate_natural_closed_window
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:45:50.608699+00:00
-- url     : https://prove2.me/theorems/dfcb9c28-e822-5d17-adbb-af8bae61e057
-- title:
--   Conditional whole-line gradient regularity on a closed time window
-- statement:
--   Fix chemotaxis parameters $m,\alpha,\gamma\ge1$ and $\chi\in\mathbb R$, respectively the mobility exponent, reaction exponent, signal production exponent, and sensitivity. Of these parameters only $m$ enters the asserted estimates, through the exponent $\sigma=1/2$ for $m=1$ and $\sigma=\min\{1,m-1\}/2$ otherwise. Let $\eta,c\in\mathbb R$ be the exponential weight parameter and moving-frame speed. Write $S_{\eta,c}(\tau)$ for the scalar whole-line heat operator with drift $c$ at elapsed time $\tau$, conjugated by multiplication by $e^{\eta x}$ in the spatial coordinate $x$.
--
--   Let $a<L\le R$ be real times with $R-L\le1$. Let $W,D,f,g$ be real scalar fields of time and whole-line space, representing the weighted field, its prescribed spatial derivative on $[L,R]$, the weighted forcing, and the unweighted forcing, respectively. The result is conditional on the following hypotheses. The slice $W(a,\cdot)$ is almost everywhere strongly measurable and square integrable for spatial Lebesgue measure. For every $r\in[L,R]$ and $z\in\mathbb R$, assume
--   $$
--   W(r,z)=\bigl(S_{\eta,c}(r-a)W(a,\cdot)\bigr)(z)
--   +\int_a^r\bigl(S_{\eta,c}(r-q)f(q,\cdot)\bigr)(z)\,dq.
--   $$
--   Here $q$ is the integration time and $z$ is the spatial evaluation point. For every $r\in[L,R]$ and $x\in\mathbb R$, assume that the classical spatial derivative of $W(r,\cdot)$ at $x$ exists and equals $D(r,x)$.
--
--   Let $C,K\ge0$ and $\beta>0$ be a bound on the squared forcing norm, a bound on the absolute unweighted forcing, and a local time Hölder exponent, respectively. Assume that $f$ is jointly measurable and that for each $q\in[a,R]$ its spatial slice is almost everywhere strongly measurable and square integrable, with $\int_{\mathbb R} f(q,x)^2\,dx\le C$. For each natural number $n$, assume there exists $H_n\ge0$ such that for every $s,t\in[a,R]$ with $|s-t|\le1$ and every $x\in[-n,n]$, one has $|f(s,x)-f(t,x)|\le H_n|s-t|^\beta$. For every $q\in(a,R]$, assume that $g(q,\cdot)$ is almost everywhere strongly measurable and that for every $y\in\mathbb R$ one has $|g(q,y)|\le K$ and $f(q,y)=e^{\eta y}g(q,y)$.
--
--   There exist a trajectory $X$ from $\mathbb R$ into real $L^2(\mathbb R)$ and constants $B_X,H_X\ge0$ with the following properties. All almost everywhere statements and spatial integrals use Lebesgue measure, and $\|\cdot\|_2$ is the corresponding norm.
--
--   1. The trajectory $X$ is continuous on $[L,R]$.
--   2. For each $r\in[L,R]$, $X(r)$ agrees almost everywhere with $D(r,\cdot)$, the function $D(r,\cdot)^2$ is integrable, and $\|X(r)\|_2\le B_X$.
--   3. With the same constant $H_X$, the two time estimates are
--   $$
--   \begin{aligned}
--   \|X(s)-X(t)\|_2&\le H_X\sqrt{|s-t|},\\
--   \|X(s)-X(t)\|_2&\le H_X|s-t|^\sigma
--   \end{aligned}
--   \qquad (s,t\in[L,R]).
--   $$
--   4. For every $s,t\in[L,R]$, the pointwise derivative fields satisfy $\int_{\mathbb R}(D(s,x)-D(t,x))^2\,dx\le (H_X|s-t|^\sigma)^2$.
--
--   The result realizes the classical spatial derivative in the whole-line $L^2$ space and gives both the half-Hölder time estimate and its counterpart at the exponent set by the chemotactic mobility.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGradientCandidateNatural.lean, lines 1277-1540, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
import Definitions.hex_18.hex_60.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientCandidate
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis

theorem Chemotaxis.Paper1.exists_weightedMovingHeatFullGradientCandidate_natural_closed_window
    (p : CMParams)
    {eta c a L R alpha C Kraw : ℝ}
    (haL : a < L) (hLR : L ≤ R) (hdiam : R - L ≤ 1)
    (halpha : 0 < alpha) (hC : 0 ≤ C) (hKraw : 0 ≤ Kraw)
    {W Wx f raw : ℝ → ℝ → ℝ}
    (hWa_meas : AEStronglyMeasurable (W a) volume)
    (hWa_sq : Integrable (fun x : ℝ => W a x ^ 2) volume)
    (hrestart : ∀ r ∈ Set.Icc L R, ∀ z,
      W r z = weightedMovingHeatEta eta c (r - a) (W a) z +
        weightedMovingHeatValueHistory eta c a r f z)
    (hWr_deriv : ∀ r ∈ Set.Icc L R, ∀ x,
      HasDerivAt (W r) (Wx r x) x)
    (hf_meas : ∀ q ∈ Set.Icc a R,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a R,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a R, (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hf_local : ∀ n : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a R, ∀ t ∈ Set.Icc a R,
        |s - t| ≤ 1 → ∀ x ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
          |f s x - f t x| ≤ H * |s - t| ^ alpha)
    (hjoint : Measurable (Function.uncurry f))
    (hraw_meas : ∀ q ∈ Set.Ioc a R,
      AEStronglyMeasurable (raw q) volume)
    (hraw_bound : ∀ q ∈ Set.Ioc a R, ∀ y, |raw q y| ≤ Kraw)
    (hfactor : ∀ q ∈ Set.Ioc a R, ∀ y,
      f q y = Real.exp (eta * y) * raw q y) :
    ∃ X : ℝ → WholeLineRealL2, ∃ BX HX : ℝ,
      0 ≤ BX ∧ 0 ≤ HX ∧
      ContinuousOn X (Set.Icc L R) ∧
      (∀ r ∈ Set.Icc L R,
        (((X r : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] Wx r)) ∧
      (∀ r ∈ Set.Icc L R,
        Integrable (fun x : ℝ => Wx r x ^ 2) volume) ∧
      (∀ r ∈ Set.Icc L R, ‖X r‖ ≤ BX) ∧
      (∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
        ‖X s - X t‖ ≤ HX * Real.sqrt |s - t|) ∧
      (∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
        ‖X s - X t‖ ≤ HX * |s - t| ^ forcingTimeExponent p) ∧
      ∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
        (∫ x : ℝ, (Wx s x - Wx t x) ^ 2) ≤
          (HX * |s - t| ^ forcingTimeExponent p) ^ 2 := by sorry
