-- Prove2me | Theorems.hex_f0.hex_d3.Thm_FoundationsRL_LSVI_lemma_28_explicit
-- name    : FoundationsRL.LSVI.lemma_28_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:44.530666+00:00
-- url     : https://prove2.me/theorems/f0d33585-18a3-545b-956f-c1204a189e15
-- title:
--   Lemma 28 with explicit constant $c_0=C_1+16/\log 2$
-- statement:
--   Lemma 28 with an explicit constant.
--
--   Let $C_1\ge0$ and $c\ge C_1+16/\log2$. Run LSVI-UCB with $\rho=2\sqrt d$ and $R=c\,d^2\log(HT/\delta)$ in a low-rank MDP, with $HT\ge2$ and $\delta\in(0,1)$, and suppose that for all $t\in[T]$, $h\in[H]$,
--   $$\sum_{i<t}\big(\hat Q^t_h(s^i_h,a^i_h)-[\mathcal T^M_h\bar Q^t_{h+1}](s^i_h,a^i_h)\big)^2\le C_1d^2\log(HT/\delta).$$
--   Then for all $t,h$ and $(x,b)$:
--
--   1. $|\hat Q^t_h(x,b)-[\mathcal T^M_h\bar Q^t_{h+1}](x,b)|\le\sqrt{(C_1+16/\log2)\,d^2\log(HT/\delta)}\;\|\phi(x,b)\|_{(\Sigma^t_h)^{-1}}$;
--   2. $\bar Q^t_h(x,b)\ge Q^{M,\star}_h(x,b)$.
--
--   This is Lemma 28 with the constant $c_0=C_1+16/\log 2$ made explicit, which is what the proof of Proposition 46 needs.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory

namespace FoundationsRL.LSVI

universe u v w

theorem lemma_28_explicit {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (δ C₁ c : ℝ) (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ)
    (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → A)
    (hC₁ : 0 ≤ C₁) (hc : C₁ + 16 / Real.log 2 ≤ c)
    (hM : IsLowRank M H ϕ) (hHT : 2 ≤ H * T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (htr : IsLSVITrace ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) (2 * Real.sqrt d) H T
      s r θhat pol)
    (hreg : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
      ∑ i ∈ Finset.Ico 1 t,
          (inner ℝ (ϕ (s i h) (pol i h (s i h))) (θhat t h) -
            M.bellman h
              (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
                (fun j k => pol j k (s j k)) θhat t (h + 1))
              (s i h) (pol i h (s i h))) ^ 2
        ≤ C₁ * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) :
    ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ x b,
      |inner ℝ (ϕ x b) (θhat t h) -
          M.bellman h
            (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
              (fun j k => pol j k (s j k)) θhat t (h + 1)) x b| ≤
        Real.sqrt ((C₁ + 16 / Real.log 2) * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) *
          ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ x b) ∧
      M.Qstar H h x b ≤
        Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
          (fun j k => pol j k (s j k)) θhat t h x b := by
  sorry

end FoundationsRL.LSVI
