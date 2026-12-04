-- Prove2me | Theorems.hex_fe.hex_4c.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_formOrd_eq
-- name    : GlobalTheory.FieldPair.Place.IsFormOrd.formOrd_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:03:26.029955+00:00
-- url     : https://prove2.me/theorems/fe4c7a62-22e2-5b40-98fa-6b87f11e85f1
-- title:
--   Is Form Ord: form Ord eq
-- statement:
--   The Is Form Ord construction uses the form Ord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L141-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L141-L145

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
open GlobalTheory.FieldPair.Place
variable {c : k →+* K} (E : Place c) {n : ℕ}
variable {E}

theorem GlobalTheory.FieldPair.Place.IsFormOrd.formOrd_eq {η : Forms c n} {a : ℤ} (h : E.IsFormOrd η a) :
    E.formOrd η = a := by sorry
