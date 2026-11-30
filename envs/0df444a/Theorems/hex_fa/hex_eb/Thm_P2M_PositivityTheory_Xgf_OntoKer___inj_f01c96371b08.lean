-- Prove2me | Theorems.hex_fa.hex_eb.Thm_P2M_PositivityTheory_Xgf_OntoKer___inj_f01c96371b08
-- name    : P2M_PositivityTheory_Xgf_OntoKer___inj_f01c96371b08
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:37.842989+00:00
-- url     : https://prove2.me/theorems/faebf262-7318-591c-8802-8443b59c67b5
-- title:
--   P2 M Positivity Theory Xgf Onto Ker   inj f01c96371b08: P2 M Positivity Theory Xgf Onto Ker   inj f01c96371b08
-- statement:
--   The P2 M Positivity Theory Xgf Onto Ker   inj f01c96371b08 construction uses the P2 M Positivity Theory Xgf Onto Ker   inj f01c96371b08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean#L67-L68

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 100000
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)

theorem P2M_PositivityTheory_Xgf_OntoKer___inj_f01c96371b08 : Function.Injective (Ψ X) := by sorry

alias «PositivityTheory».«Xgf».«OntoKer».«Ψ_inj» := P2M_PositivityTheory_Xgf_OntoKer___inj_f01c96371b08
