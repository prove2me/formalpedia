-- Prove2me | Theorems.hex_e4.hex_6d.Thm_GlobalTheory_PowActProbe_isMonHom_of_coord
-- name    : GlobalTheory.PowActProbe.isMonHom_of_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:55:19.918683+00:00
-- url     : https://prove2.me/theorems/e46d08db-0eee-5af7-8782-fa126c80601e
-- title:
--   Pow Act Probe: is Mon Hom of coord
-- statement:
--   The Pow Act Probe construction uses the is Mon Hom of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsPowWithAction.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsPowWithAction.lean#L28-L31

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxRosati
import Definitions.hex_c7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowOActOfGlobalFns
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesDvrAdmissibleXIdeal
import Definitions.hex_1a.hex_2b.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPowWithAction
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowActProbe
variable {R : Type} [CommRing R] [IsDomain R] {D' D : DegPre R} {n : ℕ}

theorem GlobalTheory.PowActProbe.isMonHom_of_coord (pD : IsPowDeg D' D n) (f : D.P.A ⟶ D.P.A) [IsMonHom f] (f' : D'.P.A ⟶ D'.P.A)
    (h : ∀ i, f' ≫ pD.pw.pr i = pD.pw.pr i ≫ f) : IsMonHom f' := by sorry
