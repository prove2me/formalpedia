-- Prove2me | Theorems.hex_f3.hex_58.Thm_Young_Hybrid_norm_shiftH_le
-- name    : Young.Hybrid.norm_shiftH_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:36:33.558011+00:00
-- url     : https://prove2.me/theorems/f358ae03-2e5f-529d-baec-7568718ccc94
-- title:
--   Pointwise bound for H(y)
-- statement:
--   **Pointwise bound for $H(y)$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Prop53Final`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Final.lean#L189-L259

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.norm_shiftH_le (w : YWeight) {Q T N Y ε B D K K₃ : ℝ} {k : ℕ} (hT : 0 < T)
    (hB : ∀ x, w.w x ≤ B) (hk : 1 ≤ k) (hε : 0 < ε) (hYQ : Y ≤ 2 * Q) (hD0 : 0 ≤ D)
    (α : ℕ × ℕ → ℂ) (y : ℝ) (hκ : ∀ r c, ‖kappa Q Y ε k r y c‖ ≤ K)
    (hD : ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Y → (∀ p, p.Prime → p ∣ r → p ∣ k) →
      ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 * Y / r → ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
        YoungBound allΘ (2 ^ j) (r * k) U N D)
    (hsep : ∑ S ∈ (primeBox k N).powerset, ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
        ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2) ≤ K₃ * ∑ u ∈ pairs N, ‖α u‖ ^ 2) :
    ‖shiftH w Q T N Y ε k α y‖ ≤
      ∑ r ∈ moduliW Q, (if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
        ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) *
        (K * B * (3 / 2 * D * (K₃ * ∑ u ∈ pairs N, ‖α u‖ ^ 2))) := by sorry
