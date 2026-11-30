-- Prove2me | Theorems.hex_ea.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_exists_mul_mem_sec_one_066fe1482f6c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_exists_mul_mem_sec_one_066fe1482f6c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:57.730717+00:00
-- url     : https://prove2.me/theorems/ea196f80-2a9d-5398-8f70-837f9732a11e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested exists mul mem sec one 066fe1482f6c: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested exists mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested exists mul mem sec one 066fe1482f6c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested exists mul mem sec one 066fe1482f6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLatticeNested.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLatticeNested.lean#L20-L40

import Mathlib
import Definitions.hex_6e.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockChainSum
import Definitions.hex_87.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockTop
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_27.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_RelIndexNeZeroOfMulMem
import Definitions.hex_6c.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLatticeNested
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLatticeNested
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_exists_mul_mem_sec_one_066fe1482f6c (x : Ix κ → Ω) (B : Matrix (Ix κ) (Ix κ) ℚ) :
    ∃ M : ℕ, 0 < M ∧ ∀ s ∈ sec ℤ (matAct B x) 1, (M : Ω) * s ∈ sec ℤ x 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLatticeNested».«exists_mul_mem_sec_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_exists_mul_mem_sec_one_066fe1482f6c
