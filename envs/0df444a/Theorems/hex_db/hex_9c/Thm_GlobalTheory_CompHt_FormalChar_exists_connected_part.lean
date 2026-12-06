-- Prove2me | Theorems.hex_db.hex_9c.Thm_GlobalTheory_CompHt_FormalChar_exists_connected_part
-- name    : GlobalTheory.CompHt.FormalChar.exists_connected_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:34.131299+00:00
-- url     : https://prove2.me/theorems/db9cfd89-f784-5eb7-b178-954f59490a0b
-- title:
--   Formal Char: exists connected part
-- statement:
--   The Formal Char construction uses the exists connected part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L102-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L102-L174

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AddOfPtPt
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_SeriesCharacter_exists_connected_part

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.FormalChar
open GlobalTheory.KernelNoTorsion GlobalTheory.TorsionCharacter GlobalTheory.TangentPow GlobalTheory.GmPoints
variable {p : ℕ} {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]

theorem GlobalTheory.CompHt.FormalChar.exists_connected_part [IsAlgClosed C] [CharZero C] (hv : v.Integers O) (hp : p ≠ 0)
    (G : Over (Sp O)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (hN : N ≠ 0) [hfi : IsFinite (torsion G N).hom]
    [Flat (torsion G N).hom] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra O A) (X : specO O A ⟶ torsion G N) (I : Ideal A) (m : ℕ),
      Module.Finite O A ∧ Module.Flat O A ∧ (∀ a b : A, (∀ φ : A →ₐ[O] O, φ a = φ b) → a = b) ∧
      ptMap (Ideal.Quotient.mkₐ O I) ≫ X ≫ torsion.ι G N = 1 ∧ I ^ m ≤ Ideal.span {(p : A)} ∧
      ∀ (R : Type) [CommRing R] [Algebra O R] (w : specO O (DualNumber R) ⟶ torsion G N),
        ptMap (TrivSqZeroExt.fstHom O R R) ≫ w ≫ torsion.ι G N = 1 →
          ∃ ψ : A →ₐ[O] DualNumber R, w = ptMap ψ ≫ X := by sorry
