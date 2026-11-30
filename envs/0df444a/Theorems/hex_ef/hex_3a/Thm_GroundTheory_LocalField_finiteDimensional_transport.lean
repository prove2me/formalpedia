-- Prove2me | Theorems.hex_ef.hex_3a.Thm_GroundTheory_LocalField_finiteDimensional_transport
-- name    : GroundTheory.LocalField.finiteDimensional_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:48.724166+00:00
-- url     : https://prove2.me/theorems/ef3ad590-e466-51af-80e2-def618582a1c
-- title:
--   Local Field: finite Dimensional transport
-- statement:
--   The Local Field construction uses the finite Dimensional transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L54-L55

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' A B : Type*} [Field K] [Field K'] [Field A] [Field B] [Algebra K A] [Algebra K' B]
  (e : K ≃+* K') (f : A ≃+* B) (hf : ∀ x : K, f (algebraMap K A x) = algebraMap K' B (e x))
include e f hf

theorem GroundTheory.LocalField.finiteDimensional_transport [FiniteDimensional K A] : FiniteDimensional K' B := by sorry
