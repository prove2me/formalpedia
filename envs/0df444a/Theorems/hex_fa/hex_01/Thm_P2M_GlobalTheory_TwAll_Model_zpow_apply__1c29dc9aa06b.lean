-- Prove2me | Theorems.hex_fa.hex_01.Thm_P2M_GlobalTheory_TwAll_Model_zpow_apply__1c29dc9aa06b
-- name    : P2M_GlobalTheory_TwAll_Model_zpow_apply__1c29dc9aa06b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:33.903131+00:00
-- url     : https://prove2.me/theorems/fa0147aa-9952-5502-8d1a-dbdc658e0f60
-- title:
--   P2 M Global Theory Tw All Model zpow apply  1c29dc9aa06b: P2 M Global Theory Tw All Model zpow apply  1c29dc9aa06b
-- statement:
--   The P2 M Global Theory Tw All Model zpow apply  1c29dc9aa06b construction uses the P2 M Global Theory Tw All Model zpow apply  1c29dc9aa06b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L15-L16

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X}

theorem P2M_GlobalTheory_TwAll_Model_zpow_apply__1c29dc9aa06b (i : X.Tw) (Q : Finset (PlE D.host)) (k : ℕ) (ψ : X.RCG i Q →* (X.Ok i k)ˣ) (a : ℤ)
    (g : X.RCG i Q) : (ψ ^ a) g = (ψ g) ^ a := by sorry

alias «GlobalTheory».«TwAll».«Model».«zpow_apply'» := P2M_GlobalTheory_TwAll_Model_zpow_apply__1c29dc9aa06b
