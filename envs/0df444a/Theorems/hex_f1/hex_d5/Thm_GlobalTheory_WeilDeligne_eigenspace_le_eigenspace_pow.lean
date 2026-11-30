-- Prove2me | Theorems.hex_f1.hex_d5.Thm_GlobalTheory_WeilDeligne_eigenspace_le_eigenspace_pow
-- name    : GlobalTheory.WeilDeligne.eigenspace_le_eigenspace_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:05:03.577958+00:00
-- url     : https://prove2.me/theorems/f1d59193-e92a-4d58-a8ca-c79e30488413
-- title:
--   Weil Deligne: eigenspace le eigenspace pow
-- statement:
--   The Weil Deligne construction uses the eigenspace le eigenspace pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenspaceLeEigenspacePow.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenspaceLeEigenspacePow.lean#L9-L15

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowEqPowOfWeilDegreeEqSmoothStatement
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceLeEigenspacePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne

theorem GlobalTheory.WeilDeligne.eigenspace_le_eigenspace_pow {V : Type*} [AddCommGroup V] [Module ℂ V] (f : End ℂ V)
    (α : ℂ) (m : ℕ) : f.eigenspace α ≤ (f ^ m).eigenspace (α ^ m) := by sorry
