-- Prove2me | Theorems.hex_f5.hex_80.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_kk
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.mem_kk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:18.885502+00:00
-- url     : https://prove2.me/theorems/f580c62c-f5e4-51e9-be27-ed1c50a68010
-- title:
--   Kernel Lattice Base Change: mem kk
-- statement:
--   The Kernel Lattice Base Change construction uses the mem kk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L169-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L169-L175

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
variable {F : Type} [Zero F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.mem_kk (D : LieLatticeData Ω F n Sg r s) (τ : Sg) (i : ℕ) (m : Fin (r τ) → Ω) :
    m ∈ D.kk τ i ↔ ∃ g, (g, m) ∈ D.Th τ ∧ g ∈ vanSub Ω F n i := by sorry
