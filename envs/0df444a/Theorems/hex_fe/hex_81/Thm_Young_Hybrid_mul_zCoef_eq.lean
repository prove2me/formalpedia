-- Prove2me | Theorems.hex_fe.hex_81.Thm_Young_Hybrid_mul_zCoef_eq
-- name    : Young.Hybrid.mul_zCoef_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:33.396079+00:00
-- url     : https://prove2.me/theorems/fe81b31c-5753-53ac-aaa6-5ace209e4811
-- title:
--   (c/phi(c)) zCoef_{c,d}(m) = cm/phi(cm)
-- statement:
--   **$(c/\varphi (c)) zCoef_{c,d}(m) = cm/\varphi (cm)$** for $(m, d) = 1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ModuliSeries`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ModuliSeries.lean#L74-L97

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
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
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.mul_zCoef_eq {c d m : ℕ} (hc : c ≠ 0) (hm : m ≠ 0) (hmd : Nat.Coprime m d) :
    (c : ℂ) / (c.totient : ℂ) * zCoef c d m = ((c * m : ℕ) : ℂ) / ((c * m).totient : ℂ) := by sorry
