-- Prove2me | Theorems.hex_e1.hex_f7.Thm_RecoveryStorage3SUM_Param_lemma_4_7
-- name    : RecoveryStorage3SUM.Param.lemma_4_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:06.459488+00:00
-- url     : https://prove2.me/theorems/e1f76508-a9af-43bf-879a-f580ddef883e
-- title:
--   Discovery finds every unmarked pair w.h.p. (parametric)
-- statement:
--   Let $L\ge1$, and suppose every part of a balanced partition gives a self-map of $[2p]$, that is, $|B|\lceil n/L\rceil\le 2R_p$. Suppose the attempts with $|M_r|\le 2\tau$ among the passing ones make up at least a quarter of all attempts. Let the $KL$ inverters of a run come from a randomized family that is correct on every query except with probability $\eta$. Then, averaged over such attempts, the probability that some pair of $M_r$ is not discovered by $\mathrm{Recover}(r)$ is at most
--
--   $$4\cdot 2\tau\Bigl(\frac{2\tau}{L}\Bigr)^K+KL\eta.$$
--
--   This is a parametric version of the paper's Lemma 4.7. The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma 4.7 (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open Classical MeasureTheory RecoveryStorage3SUM.Adaptive in
theorem lemma_4_7 (A B R : Finset ℤ) (c : ℤ) (τ Rp θ K L : ℕ) (hL : 1 ≤ L)
    (hsize : B.card * ((A.card + L - 1) / L) ≤ 2 * Rp)
    (hS : ((attemptSpaceP A Rp K L).card : ℝ) ≤
      4 * ((((passingAttemptsP A B R Rp θ K L).filter fun x =>
          (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ)).card : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (build : Fin K × Fin L → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hbuild : InverterLaw μ build η) :
    unifAvg ((passingAttemptsP A B R Rp θ K L).filter fun x =>
          (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ)
        (fun x => μ.real {ω | ¬ ∀ ab ∈ unmarkedClass A B R x.1 (residue x.1 c),
          ab.1 ∈ discovered B R (toRun x) (runInverters B R build (toRun x) ω) (residue x.1 c)}) ≤
      4 * (2 * τ * ((2 * τ : ℝ) / L) ^ K) + K * L * η := by sorry

end RecoveryStorage3SUM.Param
