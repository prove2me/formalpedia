-- Prove2me | Theorems.hex_f9.hex_35.Thm_GlobalTheory_UPoinc_LocSpread_exists_model_of_subring
-- name    : GlobalTheory.UPoinc.LocSpread.exists_model_of_subring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:13.290408+00:00
-- url     : https://prove2.me/theorems/f9353c60-f666-5618-87fa-c4eb83c328a3
-- title:
--   Loc Spread: exists model of subring
-- statement:
--   The Loc Spread construction uses the exists model of subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitIntCastStalkIff.lean#L294-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitIntCastStalkIff.lean#L294-L307

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.LocSpread
set_option backward.isDefEq.respectTransparency false
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {w : M.Z}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}

theorem GlobalTheory.UPoinc.LocSpread.exists_model_of_subring {Xo : Moduli D l} {c : Coeff l} {S R₁ : Subalgebra o Ω} (hS : R₁ ≤ S) {R : Subring S}
    {P : PolAV (Sp R)} {v : Sp S ⟶ Xo.XF c} (h : UOver Xo c P R.subtype v) {t : Finset R}
    (ht : Algebra.adjoin ℤ (t : Set R) = ⊤) (hR : (fun a : R => ((a : S) : Ω)) '' t ⊆ R₁) :
    ∃ P₁ : PolAV (Sp R₁), UOver Xo c P₁ (Subalgebra.inclusion hS).toRingHom v := by sorry
