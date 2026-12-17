-- Prove2me | Theorems.hex_fd.hex_c0.Thm_Young_Hybrid_shiftH_eq
-- name    : Young.Hybrid.shiftH_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:35:52.267843+00:00
-- url     : https://prove2.me/theorems/fdc0712e-4be3-5133-8b22-5f2ad488529e
-- title:
--   The separated H(y)
-- statement:
--   **The separated $H(y)$**: $H(y) = Σ_r Σ_S a_{r,S}(y) Σ_\chi  \kappa _r(c) B_{r,S}(\chi )$, with $a_{r,S} = 1[r k-smooth] rk \prod _S f_p$ and $B_{r,S}(\chi )$ the bilinear form $sepForm$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Prop53Shift`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Shift.lean#L342-L374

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

theorem Young.Hybrid.shiftH_eq (w : YWeight) {Q T N Y ε : ℝ} {k : ℕ} (hk : k ≠ 0) (hε : 0 < ε)
    (α : ℕ × ℕ → ℂ) (y : ℝ) :
    shiftH w Q T N Y ε k α y =
      ∑ r ∈ moduliW Q, ∑ S ∈ (primeBox k N).powerset,
        ((if ∀ p, p.Prime → p ∣ r → p ∣ k then ((r * k : ℕ) : ℂ) else 0) *
          ∏ p ∈ S, sepF (ε + y * Complex.I) p) *
        ∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x := by sorry
