-- Prove2me | Theorems.hex_de.hex_bd.Thm_Chemotaxis_Paper1_wholeLine_le_of_weighted_resolver_reaction_supersolution
-- name    : Chemotaxis.Paper1.wholeLine_le_of_weighted_resolver_reaction_supersolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:09.108657+00:00
-- url     : https://prove2.me/theorems/debd88b8-31df-524a-b493-cf56c1004d34
-- title:
--   Conditional upper comparison from a lower elliptic resolvent bound
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, logistic reaction, and elliptic source, respectively, and let $\chi>0$ be the chemotactic sensitivity. Let $T>0$ be the time horizon, $G\ge 0$ the common range bound, and $D_-\in\mathbb R$ a lower bound for the elliptic resolvent. Let $q(t,x)$ be a jointly continuous real-valued population on $\mathbb R^2$, with $t$ denoting time and $x$ position. Let $a$ be a continuous real-valued function on $\mathbb R$ serving as a spatially constant upper comparison function. For every $t\in[0,T]$, assume $a(t)\in[0,G]$ and $q(t,x)\in[0,G]$ for every $x\in\mathbb R$. Assume $q(0,x)\le a(0)$ for every $x\in\mathbb R$. There are no spatial boundary conditions.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume the ordinary time derivative $q_t$ and the first and second spatial derivatives $q_x$ and $q_{xx}$ exist and satisfy
--   $$
--   q_t=q_{xx}-\chi\bigl(m q^{m-1}q_xv_x+q^m(v-q^\gamma)\bigr)+q(1-q^\alpha).
--   $$
--   Here $v(t,\cdot)$ is the bounded whole-line elliptic resolvent satisfying $v-v_{xx}=q^\gamma$, and $v_x$ is its spatial derivative. Assume $D_-\le v(t,x)$ for every $t\in(0,T]$ and every $x\in\mathbb R$. For every $t\in(0,T]$, assume the ordinary derivative $a'(t)$ exists and satisfies
--   $$
--   a(t)\bigl(1-a(t)^\alpha\bigr)+\chi a(t)^m\bigl(a(t)^\gamma-D_-\bigr)\le a'(t).
--   $$
--   The conditional conclusion is
--   $$
--   q(t,x)\le a(t)\qquad \text{for every }t\in[0,T]\text{ and every }x\in\mathbb R.
--   $$
--
--   The result uses a lower bound on the coupled elliptic field to turn a scalar differential supersolution into a pointwise upper bound for the population.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosWholeLineComparisonNatural.lean, lines 524-807, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLine_le_of_weighted_resolver_reaction_supersolution
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T G Dlo : ℝ} {q : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    (hT : 0 < T) (hG : 0 ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hconta : Continuous a)
    (hqrange : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (harange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      a t ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, q 0 x ≤ a 0)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (htimea : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt a (deriv a t) t)
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x))
    (hresolver : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      Dlo ≤ frozenElliptic p (q t) x)
    (hpdea : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      reactionFun p.α (a t) +
          p.χ * (a t) ^ p.m * ((a t) ^ p.γ - Dlo) ≤
        deriv a t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, q t x ≤ a t := by sorry
