-- Prove2me | Theorems.hex_f9.hex_80.Thm_GlobalTheory_Mean4O_ht_adlOf_eq
-- name    : GlobalTheory.Mean4O.ht_adlOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:17:21.723955+00:00
-- url     : https://prove2.me/theorems/f9804f2e-41ef-5980-a8d9-40fef41eae8b
-- title:
--   Mean4 O: ht adl Of eq
-- statement:
--   The Mean4 O construction uses the ht adl Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightWeightRootChange.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightWeightRootChange.lean#L88-L96

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e) {C : CxSt F}

theorem GlobalTheory.Mean4O.ht_adlOf_eq (hm : Mets Y C) (h₀ : ∀ (σ : F →+* ℂ) (n : Letter Dw → ℤ), C.Met Y.Y σ (divOf Y n))
    (w : Sym E →₀ ℤ) {R : Option ℝ} (hR : parOf w = R) {n : Letter Dw → ℤ} (hn : expo Dw w = n) {x : Y.Y.X}
    (hx : IsClosed ({x} : Set Y.Y.X)) :
    (adlOf Y hm w).ht x = (adlOf Y (fun _ => h₀) w).ht x -
      (∑ σ : F →+* ℂ, ∑ᶠ (z : Pts Y.Y σ) (_ : under z = x), lnRatio (hm R σ n) (h₀ σ n) z) /
        ((Module.finrank ℚ F : ℝ) * (Nat.card {y : AlgPt Y.Y // below y.1 = x} : ℝ)) := by sorry
