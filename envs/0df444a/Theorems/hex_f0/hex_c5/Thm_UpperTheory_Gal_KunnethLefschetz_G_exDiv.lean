-- Prove2me | Theorems.hex_f0.hex_c5.Thm_UpperTheory_Gal_KunnethLefschetz_G_exDiv
-- name    : UpperTheory.Gal.KunnethLefschetz.G.exDiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:44:18.237601+00:00
-- url     : https://prove2.me/theorems/f0c5bb41-ebb8-5ec9-9fb8-6a7a12f0b4d3
-- title:
--   G: ex Div
-- statement:
--   The G construction uses the ex Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/ExistsUnit.lean#L151-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/ExistsUnit.lean#L151-L179

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_cd.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpOff
import Definitions.hex_e2.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_ExistsUnit
import Theorems.hex_eb.hex_30.Thm_GroundTheory_Arith_SchemeCoh_inter_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.DifferentialFormSections
open FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh (inter inter_le inter_le_comp mem_inter_iff)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G

theorem UpperTheory.Gal.KunnethLefschetz.G.exDiv : ExDiv := by sorry
