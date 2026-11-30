-- Prove2me | Theorems.hex_f0.hex_a0.Thm_GlobalTheory_OrderGerm_ord_holds
-- name    : GlobalTheory.OrderGerm.ord_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:27:29.042629+00:00
-- url     : https://prove2.me/theorems/f0a036cf-6946-568b-a41f-1b4bad121e07
-- title:
--   Order Germ: ord holds
-- statement:
--   The Order Germ construction uses the ord holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/JetDUnique.lean#L85-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/JetDUnique.lean#L85-L107

import Mathlib
import Definitions.hex_f8.hex_b5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_OrdStatement
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_72.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetDUnique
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
open GlobalTheory GlobalTheory.OrderGerm
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix3
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.OrderGerm.ord_holds : OrdStatement := by sorry
