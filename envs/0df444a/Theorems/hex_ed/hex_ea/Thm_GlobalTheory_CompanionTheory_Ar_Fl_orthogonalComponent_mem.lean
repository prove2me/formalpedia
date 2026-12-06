-- Prove2me | Theorems.hex_ed.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Fl_orthogonalComponent_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.orthogonalComponent_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:03:31.470483+00:00
-- url     : https://prove2.me/theorems/edeae162-22af-5fda-9a11-a10e609c9033
-- title:
--   Fl: orthogonal Component mem
-- statement:
--   The Fl construction uses the orthogonal Component mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/AlgebraMapIntegralCoeffsRaw.lean#L56-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/AlgebraMapIntegralCoeffsRaw.lean#L56-L81

import Definitions.hex_8e.hex_28.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsCommonDenominatorCoeffs
import Definitions.hex_4f.hex_f9.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_AlgebraMapIntegralCoeffsRaw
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
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable (D : Datum H) {p : ℕ} (x' : Fin p → D.La) (m : ℕ)
  (hm : ∀ y a, ∃ g : 𝓞 E, (g : E) = m * projectionCoeffs D x' y a)

theorem GlobalTheory.CompanionTheory.Ar.Fl.orthogonalComponent_mem (hdet : (gramE D x').det ≠ 0) (y : D.La) : orthogonalComponent D x' m hm y ∈ orthogonalFamilyAlt D x' := by sorry
