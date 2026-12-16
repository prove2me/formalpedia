-- Prove2me | Theorems.hex_de.hex_b8.Thm_Chemotaxis_Paper1_exists_weightedMovingHeatFullGeneratorCandidate_uniform_sqrt_holder
-- name    : Chemotaxis.Paper1.exists_weightedMovingHeatFullGeneratorCandidate_uniform_sqrt_holder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:37:27.41925+00:00
-- url     : https://prove2.me/theorems/deb83160-0edb-5432-b3c8-52f220f2736b
-- title:
--   Conditional half-Hölder estimate for the full weighted heat Duhamel trajectory
-- statement:
--   Work in real $L^2(\mathbb R)$ with Lebesgue measure and norm $\|\cdot\|_2$. Let $\eta,c\in\mathbb R$ be the exponential weight parameter and the moving-frame speed. For elapsed time $\tau>0$, let $S_{\eta,c}(\tau)$ be the whole-line heat operator with drift $c$, conjugated by multiplication by $e^{\eta x}$ in the spatial coordinate $x$. Thus the full generator is $(\partial_x-\eta)^2+c(\partial_x-\eta)$, where $\partial_x$ denotes spatial differentiation. Take $S_{\eta,c}(0)$ to be the identity and $S_{\eta,c}(\tau)$ to be zero for $\tau<0$.
--
--   Let $a,L,R\in\mathbb R$ satisfy $a<L\le R$, with $a$ the starting time and $[L,R]$ the observation window. Given initial data $Z_0\in L^2(\mathbb R)$ and a forcing trajectory $F$ from $\mathbb R$ into $L^2(\mathbb R)$, set $Z(t)=S_{\eta,c}(t-a)Z_0+\int_a^t S_{\eta,c}(t-q)F(q)\,dq$, where $q$ is the integration time and the integral is valued in $L^2$. The estimate is conditional on the following bounds and measurability. For some $K,B\ge0$, assume $\|F(q)\|_2\le K$ for every $q\in[a,R]$ and $\|Z(q)\|_2\le B$ for every $q\in[L,R]$. For every real evaluation time $r$, assume that the history integrand $q\mapsto S_{\eta,c}(r-q)F(q)$ is almost everywhere strongly measurable with respect to Lebesgue measure restricted to $[a,R]$.
--
--   Then there exists $H\ge0$ such that
--   $$
--   \|Z(s)-Z(t)\|_2\le H\sqrt{|s-t|}
--   \qquad (s,t\in[L,R]).
--   $$
--
--   The estimate controls time increments of the full Duhamel trajectory in the whole-line $L^2$ norm on a closed window strictly after the starting time.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFullCandidateUniformHolder.lean, lines 19-141, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_7b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorRestartNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.exists_weightedMovingHeatFullGeneratorCandidate_uniform_sqrt_holder
    {eta c a L R K B : ℝ}
    (haL : a < L) (hLR : L ≤ R) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {F : ℝ → WholeLineRealL2} (Z₀ : WholeLineRealL2)
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hhist_meas : ∀ r : ℝ, AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a R)))
    (hcandidate_bound : ∀ q ∈ Set.Icc L R,
      ‖weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F q‖ ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
        ‖weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F s -
            weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t‖ ≤
          H * Real.sqrt |s - t| := by sorry
