-- Prove2me | Theorems.hex_e7.hex_53.Thm_GlobalTheory_UnitaryLieComplexification_cj_mk
-- name    : GlobalTheory.UnitaryLieComplexification.cj_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:04.550902+00:00
-- url     : https://prove2.me/theorems/e7536bc8-7775-53ec-b26d-bb61dce42cb7
-- title:
--   Unitary Lie Complexification: cj mk
-- statement:
--   The Unitary Lie Complexification construction uses the cj mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryLieGeneratorsRep.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryLieGeneratorsRep.lean#L60-L63

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.UnitaryLieComplexification
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.UnitaryLieComplexification.cj_mk (hu : IsUnit J.det) (X Y : lieU J) :
    cj J (X.1 + Complex.I • Y.1) = X.1 - Complex.I • Y.1 := by sorry
