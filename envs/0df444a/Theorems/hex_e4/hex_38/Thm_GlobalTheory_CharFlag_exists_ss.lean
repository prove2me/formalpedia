-- Prove2me | Theorems.hex_e4.hex_38.Thm_GlobalTheory_CharFlag_exists_ss
-- name    : GlobalTheory.CharFlag.exists_ss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:42:29.598521+00:00
-- url     : https://prove2.me/theorems/e43858ba-13c7-5821-b376-e9c6b957b4fc
-- title:
--   Char Flag: exists ss
-- statement:
--   The Char Flag construction uses the exists ss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L148-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L148-L152

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]

theorem GlobalTheory.CharFlag.exists_ss [FiniteDimensional k V] (π : Representation k Γ V) :
    ∃ σ : Representation k Γ V, IsSemisimpleModule (MonoidAlgebra k Γ) σ.asModule ∧
      ∀ g, LinearMap.charpoly (σ g) = LinearMap.charpoly (π g) := by sorry
