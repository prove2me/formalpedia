-- Prove2me | Theorems.hex_e8.hex_b3.Thm_GlobalTheory_IwLevel_HTIw_exists_pull
-- name    : GlobalTheory.IwLevel.HTIw.exists_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:47.792776+00:00
-- url     : https://prove2.me/theorems/e8b3a567-aa01-531e-a503-2d142db5d43c
-- title:
--   HTIw: exists pull
-- statement:
--   The HTIw construction uses the exists pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/Subsingleton.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/Subsingleton.lean#L32-L36

import Mathlib
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompEqOneIffPush
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_69.hex_4b.Thm_GlobalTheory_IwLevel_Chain_exists_pull
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField
open GlobalTheory GlobalTheory.IwLevel
open GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {S S' : Scheme.{0}}

theorem GlobalTheory.IwLevel.HTIw.exists_pull {s' : S' ⟶ Sp R} {s : S ⟶ Sp R} {o' : Obj b N s'} {o : Obj b N s}
    {w : Ideal (𝓞 D.F)} (C : HTIw o w) {f : S' ⟶ S} (m : ObjMap o' o f) :
    ∃ C' : HTIw o' w, HTIwMap C' C f := by sorry
