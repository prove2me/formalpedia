-- Prove2me | Theorems.hex_e4.hex_8a.Thm_GlobalTheory_GenericForm_isDomain_tensor
-- name    : GlobalTheory.GenericForm.isDomain_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:35:32.015518+00:00
-- url     : https://prove2.me/theorems/e48a89b2-0b1d-475f-bb3c-2e0aca0ff30a
-- title:
--   Generic Form: is Domain tensor
-- statement:
--   The Generic Form construction uses the is Domain tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericLinearFormPrime.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericLinearFormPrime.lean#L32-L34

import Mathlib
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularMapCAppendMapLinForm
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericLinearFormPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericForm
variable (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (N : ℕ)
variable {k A N}

theorem GlobalTheory.GenericForm.isDomain_tensor : IsDomain (MvPolynomial (Fin N) k ⊗[k] A) := by sorry
