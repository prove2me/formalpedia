-- Prove2me | Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
-- name    : Young.Hybrid.mem_allPrim
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:52.667357+00:00
-- url     : https://prove2.me/theorems/e49736b5-53b5-5f9e-8463-d90efb2bc23c
-- title:
--   Lemma mem_allPrim (module Prop53Regroup)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem mem_allPrim {B : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} :
--       x ∈ allPrim B ↔ (1 ≤ x.1 ∧ x.1 ≤ B) ∧ x.2.IsPrimitive
--   ```
--
--   It is used in the proofs of `Young.Hybrid.aSmall_eq_wGen`, `Young.Hybrid.aSmall_eq_zero_of_lt_one`, `Young.Hybrid.exists_D_dr_le`, `Young.Hybrid.exists_Om_S_le`, `Young.Hybrid.integrable_hrShift`, `Young.Hybrid.norm_pieceTerm_le`, `Young.Hybrid.norm_shiftH_le`, `Young.Hybrid.norm_wGen_hDw_le` and others.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Prop53Regroup`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Regroup.lean#L36-L41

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
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.mem_allPrim {B : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} :
    x ∈ allPrim B ↔ (1 ≤ x.1 ∧ x.1 ≤ B) ∧ x.2.IsPrimitive := by sorry
