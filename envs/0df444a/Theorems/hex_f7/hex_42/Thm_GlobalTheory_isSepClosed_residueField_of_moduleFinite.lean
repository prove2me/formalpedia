-- Prove2me | Theorems.hex_f7.hex_42.Thm_GlobalTheory_isSepClosed_residueField_of_moduleFinite
-- name    : GlobalTheory.isSepClosed_residueField_of_moduleFinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:35:45.35924+00:00
-- url     : https://prove2.me/theorems/f742727e-7c34-5bb2-a7e7-0734adfe894b
-- title:
--   Global Theory: is Sep Closed residue Field of module Finite
-- statement:
--   The Global Theory construction uses the is Sep Closed residue Field of module Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSepClosedResidueFieldOfModuleFinite.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSepClosedResidueFieldOfModuleFinite.lean#L24-L31

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSepClosedResidueFieldOfModuleFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing

theorem GlobalTheory.isSepClosed_residueField_of_moduleFinite (R T : Type) [CommRing R] [IsLocalRing R]
    [IsSepClosed (ResidueField R)] [CommRing T] [IsLocalRing T] [Algebra R T]
    [Module.Finite R T] : IsSepClosed (ResidueField T) := by sorry
