-- Prove2me | Theorems.hex_db.hex_62.Thm_GlobalTheory_StrictHensOfHens_isSepClosed_residueField
-- name    : GlobalTheory.StrictHensOfHens.isSepClosed_residueField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:01:53.679722+00:00
-- url     : https://prove2.me/theorems/db6297ef-4395-5d05-8a5e-17ddffa7f308
-- title:
--   Strict Hens Of Hens: is Sep Closed residue Field
-- statement:
--   The Strict Hens Of Hens construction uses the is Sep Closed residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneTmulOfSurjective.lean#L324-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneTmulOfSurjective.lean#L324-L330

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.StrictHensOfHens
variable {R : Type} [CommRing R] [HenselianLocalRing R] {Ω : Type} [Field Ω]
  [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω]

theorem GlobalTheory.StrictHensOfHens.isSepClosed_residueField : IsSepClosed (ResidueField (SH R Ω)) := by sorry
