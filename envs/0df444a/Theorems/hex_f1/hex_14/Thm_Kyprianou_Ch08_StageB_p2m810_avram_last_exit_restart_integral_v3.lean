-- Prove2me | Theorems.hex_f1.hex_14.Thm_Kyprianou_Ch08_StageB_p2m810_avram_last_exit_restart_integral_v3
-- name    : Kyprianou.Ch08.StageB.p2m810_avram_last_exit_restart_integral_v3
-- status  : Open
-- author  : @pageman
-- created : 2026-12-01T03:49:51.928336+00:00
-- url     : https://prove2.me/theorems/f114bad8-bae0-5ee7-87eb-d39072e4f254
-- title:
--   Exercise 8.10(iii), the restart identity for the discounted last exit at a bounded first passage
-- statement:
--   The restart identity behind Kyprianou (2006), Exercise 8.10(iii), with the strong Markov hypothesis and the stopping-time measurability made explicit.
--
--   Let $X$ be a spectrally negative Levy process on a filtered probability space $(\Omega, \mathcal{F}, P)$, let $q > 0$ be a discount, let $y$ be a level, and let $\tau$ be the first time the path shifted by $y$ goes below zero — the first time $X$ goes below $-y$ — assumed finite and bounded by $T$.
--
--   The statement compares two quantities.  The first is the expectation of the discounted last exit of the path continued from $\tau$:
--
--   $$\mathbb{E}\Big[ e^{-q \tau} \, e^{-q \ell_{\text{continued}}}\Big].$$
--
--   The second is the expectation of the same discount factor times the discounted last exit of a *fresh independent copy* of the process, restarted at the level $y + X_\tau$:
--
--   $$\mathbb{E}\Big[ e^{-q \tau} \, \mathbb{E}\big[ e^{-q \ell^{\text{fresh}}}\big]\Big].$$
--
--   The two are equal once the strong Markov restart law `Kyprianou_Ch08_StrongMarkovLaw` is assumed: the future of the path after the stopping time has, conditionally on the past, the law of a fresh copy.  The hypothesis `Kyprianou_Ch08_StoppingTimeLevels` supplies the measurability of the discount factor and of the level at the stopping time.  This is the innermost link of the Exercise 8.10(iii) chain; it feeds the outer kernel identity comparing the discounted positive last exit with the time-integrated re-entry expectation.
--
--   It replaces the earlier `p2m810_avram_last_exit_restart_integral_v2`, which is retired: that statement assumed a restart law whose right-hand side used the same sample point rather than a fresh copy.
-- source:
--   Kyprianou (2006), exact original 382-page edition, SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf; Chapter 8, Exercise 8.10(iii), physical PDF page 234. Corrected repair of the platform's p2m810_avram_last_exit_restart_integral (eb4b57e4-02ec-4bc8-b5aa-8a7bdae4c71e) and of its first repair attempt p2m810_avram_last_exit_restart_integral_v2 (c2de750c-43e2-51cc-a4db-68b7754c84a1).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_a0.hex_ae.Def_Kyprianou_Ch08_StrongMarkovLaw
import Definitions.hex_53.hex_7a.Def_Kyprianou_Ch08_StoppingTimeLevels
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- The restart identity of Exercise 8.10(iii) at a bounded first passage, with the strong
Markov restart law and the stopping-time measurability stated explicitly. -/
theorem p2m810_avram_last_exit_restart_integral_v3
    (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (q y : ℝ) (hq : 0 < q)
    (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (hτ : ∀ ω : Ω, tauMinus (shifted A.X y) 0 ω = (τ ω : WithTop ℝ≥0))
    (hRestart : StrongMarkovRestartLaw P F A.X τ T)
    (hLevels : StoppingTimeLevels P F A.X q (fun ω => tauMinus (shifted A.X y) 0 ω)) :
    (∫ ω, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 =>
      Real.exp (-q * (t : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y + A.X (t+s) ω) ()))
      (tauMinus (shifted A.X y) 0 ω) ∂P) = (∫ ω, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 =>
      Real.exp (-q * (t : ℝ)) *
        (∫ η, discountedAt q (lastExitShifted A.X (y + A.X t ω) η) ∂P))
      (tauMinus (shifted A.X y) 0 ω) ∂P) := by
  sorry

end Kyprianou.Ch08.StageB
