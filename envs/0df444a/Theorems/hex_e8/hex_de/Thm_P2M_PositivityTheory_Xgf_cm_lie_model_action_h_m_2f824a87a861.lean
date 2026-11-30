-- Prove2me | Theorems.hex_e8.hex_de.Thm_P2M_PositivityTheory_Xgf_cm_lie_model_action_h_m_2f824a87a861
-- name    : P2M_PositivityTheory_Xgf_cm_lie_model_action_h_m_2f824a87a861
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:50:33.870264+00:00
-- url     : https://prove2.me/theorems/e8dec8d5-5a65-5e77-bae9-46313a2c70b2
-- title:
--   P2 M Positivity Theory Xgf cm lie model action h m 2f824a87a861: P2 M Positivity Theory Xgf cm lie model action h m 2f824a87a861
-- statement:
--   The P2 M Positivity Theory Xgf cm lie model action h m 2f824a87a861 construction uses the P2 M Positivity Theory Xgf cm lie model action h m 2f824a87a861 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/IntegralLieModel.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/IntegralLieModel.lean#L23-L23

import Definitions.hex_99.hex_09.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_Models
import Definitions.hex_d0.hex_5c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_IntegralLieModel
import Theorems.hex_a5.hex_62.Thm_PositivityTheory_Xgf_isogeny_decomposition_product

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
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.cm_lie_model_action
open PositivityTheory.Xgf.isogeny_decomposition_product
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)

theorem P2M_PositivityTheory_Xgf_cm_lie_model_action_h_m_2f824a87a861 : (Mm X).IsActOf Xo.univ.t.act.act (ρm X) := by sorry

alias «PositivityTheory».«Xgf».«cm_lie_model_action».«hρm» := P2M_PositivityTheory_Xgf_cm_lie_model_action_h_m_2f824a87a861
