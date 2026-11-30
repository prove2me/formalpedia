-- Prove2me | Theorems.hex_e9.hex_b9.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_bc_char
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.bc_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:13.534232+00:00
-- url     : https://prove2.me/theorems/e9b938f2-6154-55fd-9a8b-8abfcf2843bf
-- title:
--   Kernel Lattice Base Change: bc char
-- statement:
--   The Kernel Lattice Base Change construction uses the bc char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L159-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L159-L165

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

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.bc_char {χ : F → Ω} {i : Fin n} {g : (Fin n → F) → Ω} (hg : g ∈ charSub χ i) :
    bcMap Ω C _ g ∈ charSub (fun a => algebraMap Ω C (χ a)) i := by sorry
