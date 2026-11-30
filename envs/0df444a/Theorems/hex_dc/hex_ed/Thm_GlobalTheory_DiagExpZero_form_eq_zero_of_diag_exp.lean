-- Prove2me | Theorems.hex_dc.hex_ed.Thm_GlobalTheory_DiagExpZero_form_eq_zero_of_diag_exp
-- name    : GlobalTheory.DiagExpZero.form_eq_zero_of_diag_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:30.094859+00:00
-- url     : https://prove2.me/theorems/dced08b9-b4e1-5645-8a55-2dff08706c11
-- title:
--   Diag Exp Zero: form eq zero of diag exp
-- statement:
--   The Diag Exp Zero construction uses the form eq zero of diag exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormEqZeroOfDiagExp.lean#L90-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormEqZeroOfDiagExp.lean#L90-L123

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormEqZeroOfDiagExp
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GCorCut Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DiagExpZero
open GlobalTheory.FrameTwistCompare (lin quad)
open MvPowerSeries (constantCoeff pderiv)

theorem GlobalTheory.DiagExpZero.form_eq_zero_of_diag_exp : ∀ (S : Type) [CommRing S] [Algebra ℚ S] (d : ℕ) (G : FGLaw S d) (w w' : Pt S 1 d), (∀ i, MvPowerSeries.constantCoeff (w i) = 0) → dLin w + dLin w' = 1 → ∀ c : Fin d → Fin d → S, (∀ i j, c i j = c j i) → Matrix.transpose (dLin w) * Matrix.of c = Matrix.of c * dLin w' → ∀ (n q : ℕ), 1 ≤ n → 1 ≤ q → (∀ e : Fin n × Fin d →₀ ℕ, e.degree ≤ 2 → MvPowerSeries.coeff e ((∏ i : Fin n, ev (n := n) ![pt S d i, comp1 w (pt S d i)] (expP (-bilL G c)) ^ q) - 1) = 0) → c = 0 := by sorry
