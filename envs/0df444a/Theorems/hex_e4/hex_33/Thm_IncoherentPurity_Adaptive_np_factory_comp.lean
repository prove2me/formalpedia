-- Prove2me | Theorems.hex_e4.hex_33.Thm_IncoherentPurity_Adaptive_np_factory_comp
-- name    : IncoherentPurity.Adaptive.np_factory_comp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:05:43.426268+00:00
-- url     : https://prove2.me/theorems/e433146b-5574-4b24-ac22-f0e906db3942
-- title:
--   Composition of simulable functions
-- statement:
--   **Composition of simulable functions (Nacu–Peres, Proposition 14(ii)).**
--
--   Let $S,T\subseteq[0,1]$. Suppose:
--
--   1. $f$ can be simulated on $T$;
--   2. $g$ can be simulated on $S$;
--   3. $g(S)\subseteq T$.
--
--   Here "simulated with uniformly bounded expected cost" means a Bernoulli factory that terminates almost surely, outputs $1$ with the prescribed probability, and uses a uniformly bounded expected number of flips. Then $f\circ g$ can be simulated on $S$ with uniformly bounded expected cost.
--
--   The factory runs the $f$-factory and produces each of its input coins by a fresh run of the $g$-factory on the original $p$-coins. By Wald's identity the expected cost is at most $C_f\,C_g$.
-- source:
--   Nacu, Peres, Fast simulation of new coins from old, Ann. Appl. Probab. 15(1A) 2005, arXiv:math/0309222, Proposition 14(ii) (p.14)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Nacu–Peres 2005, **Proposition 14(ii)** (p. 14): if `f` can be simulated on `T`, `g` on `S`
and `g(S) ⊆ T`, then `f ∘ g` can be simulated on `S` (run the `f`-factory, producing each of its
input coins by a fresh run of the `g`-factory; by Wald the expected cost is at most
`C_f · C_g`). Bounded-expected-cost version. -/
theorem np_factory_comp (S T : Set ℝ) (f g : ℝ → ℝ) (hS : S ⊆ Set.Icc 0 1)
    (hT : T ⊆ Set.Icc 0 1)
    (hf : ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ T,
        factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
        factoryCost F p ≤ ENNReal.ofReal C)
    (hg : ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
        factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (g p) ∧
        factoryCost F p ≤ ENNReal.ofReal C)
    (hgT : ∀ p ∈ S, g p ∈ T) :
    ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f (g p)) ∧
      factoryCost F p ≤ ENNReal.ofReal C := by
  sorry

end IncoherentPurity.Adaptive
