-- Prove2me | Theorems.hex_e7.hex_36.Thm_GlobalTheory_HomogCob_coeff_cob1_additive_law_mixed
-- name    : GlobalTheory.HomogCob.coeff_cob1_additive_law_mixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:33.222102+00:00
-- url     : https://prove2.me/theorems/e736fcf6-6cc6-5941-b14c-73f7b2bc1a45
-- title:
--   Homog Cob: coeff cob1 additive law mixed
-- statement:
--   The Homog Cob construction uses the coeff cob1 additive law mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L341-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L341-L377

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]

theorem GlobalTheory.HomogCob.coeff_cob1_additive_law_mixed (d : ℕ) (f : MvPowerSeries (Fin d) R) (β : Fin d →₀ ℕ) (i : Fin d)
    (hβ : β ≠ 0) :
    coeff (β.mapDomain Sum.inl + Finsupp.single (Sum.inr i) 1) (cob1 (addLaw R d) f) =
      ((β i + 1 : ℕ) : R) * coeff (β + Finsupp.single i 1) f := by sorry
