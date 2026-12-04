-- Prove2me | Theorems.hex_fb.hex_8b.Thm_GlobalTheory_Survey_StandardDeterminantUnits_val_det_le_one
-- name    : GlobalTheory.Survey.StandardDeterminantUnits.val_det_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:46:09.600483+00:00
-- url     : https://prove2.me/theorems/fb8bf215-52bf-5ba8-af23-640613691e1a
-- title:
--   Standard Determinant Units: val det le one
-- statement:
--   The Standard Determinant Units construction uses the val det le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/PlaceInjectivity/StandardDeterminantUnits.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/PlaceInjectivity/StandardDeterminantUnits.lean#L35-L44

import Mathlib
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.StandardDeterminantUnits
open Formalism.L2.Col Formalism.HermitianLatticesTheory GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Survey.StandardDeterminantUnits.val_det_le_one {P : HeightOneSpectrum (𝓞 E)} (g : Sp E n →ₗ[E] Sp E n)
    (hg : ∀ x ∈ stdAt E n P, g x ∈ stdAt E n P) : P.valuation E (LinearMap.det g) ≤ 1 := by sorry
