-- Prove2me | Theorems.hex_e4.hex_18.Thm_GlobalTheory_FactorDepth_isSatFrame_frame
-- name    : GlobalTheory.FactorDepth.isSatFrame_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:10:48.681129+00:00
-- url     : https://prove2.me/theorems/e4181ad5-bfa9-51ba-82af-38cc1795ae96
-- title:
--   Factor Depth: is Sat Frame frame
-- statement:
--   The Factor Depth construction uses the is Sat Frame frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyValExtOfOverLa.lean#L234-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyValExtOfOverLa.lean#L234-L253

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVR
import Definitions.hex_45.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartLocalDepthLeOfValuedExtensionBound
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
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
open GlobalTheory GlobalTheory.FactorDepth
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.LawLog
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (Ch : IntegralChartA3 Xo c T io y)
  {p : ℕ} [Fact p.Prime] (X : ValExt T p)

theorem GlobalTheory.FactorDepth.isSatFrame_frame (f : Lt1 Dw) : IsSatFrame (vX_vp X) (frame Ch X f) := by sorry
