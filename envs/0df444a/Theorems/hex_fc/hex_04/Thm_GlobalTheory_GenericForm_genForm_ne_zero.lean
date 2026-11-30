-- Prove2me | Theorems.hex_fc.hex_04.Thm_GlobalTheory_GenericForm_genForm_ne_zero
-- name    : GlobalTheory.GenericForm.genForm_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:23.36506+00:00
-- url     : https://prove2.me/theorems/fc04fdfc-5a6f-4088-a22e-096ee6081dbd
-- title:
--   Generic Form: gen Form ne zero
-- statement:
--   The Generic Form construction uses the gen Form ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericLinearFormPrime.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericLinearFormPrime.lean#L36-L41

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

theorem GlobalTheory.GenericForm.genForm_ne_zero (a : Fin N → A) {j : Fin N} (hu : IsUnit (a j)) :
    genForm (k := k) a ≠ 0 := by sorry
