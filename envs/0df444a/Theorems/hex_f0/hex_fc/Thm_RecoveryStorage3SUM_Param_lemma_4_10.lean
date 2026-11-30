-- Prove2me | Theorems.hex_f0.hex_fc.Thm_RecoveryStorage3SUM_Param_lemma_4_10
-- name    : RecoveryStorage3SUM.Param.lemma_4_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:04.894047+00:00
-- url     : https://prove2.me/theorems/f0fc1ce0-572c-48b2-8578-c6539543b49e
-- title:
--   Recover outputs the whole unmarked class w.h.p. (parametric)
-- statement:
--   Fix constants $H,\kappa$. There is $C>0$ with the following property. Suppose:
--
--   - $|A|=|B|=n$, and all entries and the target $c$ are bounded by $H(n+2)^\kappa$;
--   - $R$ covers all $\tau$-heavy values, with $1\le\tau$ and $4\tau\le L$;
--   - $2\le R_p\le(n+2)^5$ and $|B|\lceil n/L\rceil\le 2R_p$;
--   - the passing attempts that are clean for $c$ make up at least a quarter of all attempts;
--   - the inverters are correct except with probability $\eta$.
--
--   Then, averaged over these attempts, $\mathrm{Recover}(r)$ with cap $L$ fails to output exactly $M_r$ with probability at most
--
--   $$4\Bigl(\frac{Cn^2\log(n+2)}{R_p\tau}+2\tau\Bigl(\frac{2\tau}{L}\Bigr)^K\Bigr)+KL\eta.$$
--
--   This is a parametric version of the paper's Lemma 4.10. The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma 4.10 (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open Classical MeasureTheory RecoveryStorage3SUM.Adaptive in
theorem lemma_4_10 (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ) (τ Rp θ K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → HeavyCoveredP A B R τ → 1 ≤ τ → 4 * τ ≤ L → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      B.card * ((A.card + L - 1) / L) ≤ 2 * Rp →
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 4 * (((passingAttemptsP A B R Rp θ K L).filter fun x : ℕ × (Fin K → A → Fin L) => CleanFor B R x.1 c).card : ℝ) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (build : Fin K × Fin L → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ)
        (η : ℝ), 0 ≤ η → InverterLaw μ build η →
        unifAvg ((passingAttemptsP A B R Rp θ K L).filter fun x : ℕ × (Fin K → A → Fin L) => CleanFor B R x.1 c)
            (fun x => μ.real {ω |
              recoverOutput B R (toRun x) (runInverters B R build (toRun x) ω) L (residue x.1 c) ≠
                unmarkedClass A B R x.1 (residue x.1 c)}) ≤
          4 * (C * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ) + 2 * τ * ((2 * τ : ℝ) / L) ^ K) +
            K * L * η := by sorry

end RecoveryStorage3SUM.Param
