-- Prove2me | Theorems.hex_f1.hex_48.Thm_GlobalTheory_Cris_SmallDescent_Gen_glue
-- name    : GlobalTheory.Cris.SmallDescent.Gen.glue
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:55:36.366055+00:00
-- url     : https://prove2.me/theorems/f1485320-d0f5-4868-bc37-c89157f6e27e
-- title:
--   Gen: glue
-- statement:
--   The Gen construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L179-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L179-L196

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}

theorem GlobalTheory.Cris.SmallDescent.Gen.glue {T : Thick κ s} {ι : Type} [Fintype ι] {b : ι → T.B} (hb : Gen b)
    (g : ∀ (S : Thick κ s) (a : T ⟶ S), (∃ i, IsUnit (a.φ (b i))) → S.B)
    (hg : ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') h h', u.φ (g S a h) = g S' (a ≫ u) h') :
    ∃ t : T.B, ∀ S a h, a.φ t = g S a h := by sorry
