-- Prove2me | Theorems.hex_fc.hex_8d.Thm_GlobalTheory_T_mem_prime_pow_lattice_of_X_pow_smul_mem
-- name    : GlobalTheory.T.mem_prime_pow_lattice_of_X_pow_smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:02:06.764041+00:00
-- url     : https://prove2.me/theorems/fc8d5f97-a201-5e87-9317-4200e747835d
-- title:
--   T: mem prime pow lattice of X pow smul mem
-- statement:
--   The T construction uses the mem prime pow lattice of X pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPrimePowLatticeOfXPowSmulMemStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPrimePowLatticeOfXPowSmulMemStatement.lean#L7-L8

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrimePowLatticeOfXPowSmulMem
import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_06.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrimePowLatticeOfXPowSmulMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_prime_pow_lattice_of_X_pow_smul_mem : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] (P : PhiMod O K l e a ι) (n b : ℕ) (w z : Vec K a ι), w ∈ P.L → z ∈ P.L → ((X : K⟦X⟧) ^ e) ^ n • w = (l : K) ^ b • z → ∃ z' ∈ P.L, w = (l : K) ^ b • z' := by sorry
