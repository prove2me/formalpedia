-- Prove2me | Theorems.hex_dc.hex_d6.Thm_GlobalTheory_FibreFrame_exists_coeff
-- name    : GlobalTheory.FibreFrame.exists_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:12:28.033212+00:00
-- url     : https://prove2.me/theorems/dcd6f7f0-b98e-530d-8704-95e7ab7b0f3f
-- title:
--   Fibre Frame: exists coeff
-- statement:
--   The Fibre Frame construction uses the exists coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSectionsExtendGermRingsAndSpanFibres.lean#L134-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSectionsExtendGermRingsAndSpanFibres.lean#L134-L189

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_61.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibreFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S} (Φ : GenPts A t y) {j : ℕ} [NeZero j]

theorem GlobalTheory.FibreFrame.exists_coeff (hA : AnFin A) {N : ℕ} {β : Fin N → SecP t.PP.L (pullback.fst t.G.hom y) j}
    (hβ : ∀ s, ∃! c, Rep (pullback.snd t.G.hom y) β s c)
    (hK : ∀ i v a, HasVal (β i) (fib (Φ.x v)) (Φ.τ v) a → a ∈ Conv.convLaurent) :
    ∃ (T : ℝ) (a : A.X → ((Fin A.gB → ℂ) → ℂ) → Fin N → Conv.halfRing T),
      (∀ α, ∀ th ∈ A.Theta j α, Rep (pullback.snd t.G.hom y) β (Φ.sig j α th) fun i => a α th i) ∧
      ∃ (n : ℕ) (α : Fin n → A.X) (th : Fin n → (Fin A.gB → ℂ) → ℂ) (g : Fin N → Fin n → Conv.halfRing T),
        (∀ k, th k ∈ A.Theta j (α k)) ∧ ∀ i l, ∑ k, g i k * a (α k) (th k) l = (Pi.single i 1 : Fin N → _) l := by sorry
