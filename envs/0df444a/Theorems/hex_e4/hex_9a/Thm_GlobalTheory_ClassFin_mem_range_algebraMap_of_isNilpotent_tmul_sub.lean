-- Prove2me | Theorems.hex_e4.hex_9a.Thm_GlobalTheory_ClassFin_mem_range_algebraMap_of_isNilpotent_tmul_sub
-- name    : GlobalTheory.ClassFin.mem_range_algebraMap_of_isNilpotent_tmul_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:21:51.251852+00:00
-- url     : https://prove2.me/theorems/e49adfeb-6c95-5ef7-9c3f-b1ab568a69c8
-- title:
--   Class Fin: mem range algebra Map of is Nilpotent tmul sub
-- statement:
--   The Class Fin construction uses the mem range algebra Map of is Nilpotent tmul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemRangeAlgebraMapOfIsNilpotentTmulSub.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemRangeAlgebraMapOfIsNilpotentTmulSub.lean#L19-L46

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_e8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeAlgebraMapOfIsNilpotentTmulSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.mem_range_algebraMap_of_isNilpotent_tmul_sub (K A : Type) [Field K] [CharZero K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsReduced A] (f : A)
    (hf : IsNilpotent (f ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] f)) : f ∈ (algebraMap K A).range := by sorry
