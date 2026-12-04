-- Prove2me | Theorems.hex_fc.hex_c9.Thm_GlobalTheory_CompHt_Test_valL_vw_one_nonneg
-- name    : GlobalTheory.CompHt.Test.valL_vw_one_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:50.695285+00:00
-- url     : https://prove2.me/theorems/fcc94015-d783-521f-a994-bff0fd9f34ea
-- title:
--   Test: val L vw one nonneg
-- statement:
--   The Test construction uses the val L vw one nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L109-L112

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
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
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)

theorem GlobalTheory.CompHt.Test.valL_vw_one_nonneg (G : WTZ E) (v : Rul Xo c → EReal) (h1 : depth_vw U G v ≠ ⊤) (h2 : depth_vw U G v ≠ ⊥)
    {w : cuspW Xo c U G} (hw : w ∈ latW U G) : 0 ≤ valL_vw U G 1 v w := by sorry
