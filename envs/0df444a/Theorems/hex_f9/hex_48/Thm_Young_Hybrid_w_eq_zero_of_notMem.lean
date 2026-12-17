-- Prove2me | Theorems.hex_f9.hex_48.Thm_Young_Hybrid_w_eq_zero_of_notMem
-- name    : Young.Hybrid.w_eq_zero_of_notMem
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:21.883402+00:00
-- url     : https://prove2.me/theorems/f9486c5d-b43e-5d09-a99c-916cf6584266
-- title:
--   Lemma w_eq_zero_of_notMem (module MellinShift)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem w_eq_zero_of_notMem (w : YWeight) {u : ℝ} (hu : u ∉ Ioo (1 / 4 : ℝ) 2) : w.w u = 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.differentiable_mellinW`, `Young.Hybrid.sum_moduli_eq_tsum`, `Young.Hybrid.sum_r_eq_tsum`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MellinShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/MellinShift.lean#L174-L176

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

theorem Young.Hybrid.w_eq_zero_of_notMem (w : YWeight) {u : ℝ} (hu : u ∉ Ioo (1 / 4 : ℝ) 2) : w.w u = 0 := by sorry
