-- Prove2me | Theorems.hex_e0.hex_e1.Thm_GlobalTheory_T_couplingCoset_eq_chartPointCoset
-- name    : GlobalTheory.T.couplingCoset_eq_chartPointCoset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:44:17.141599+00:00
-- url     : https://prove2.me/theorems/e0e1946f-77e3-5804-b871-2f8432925e4d
-- title:
--   T: coupling Coset eq chart Point Coset
-- statement:
--   The T construction uses the coupling Coset eq chart Point Coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CouplingCosetEqChartPointCosetStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CouplingCosetEqChartPointCosetStatement.lean#L6-L7

import Mathlib
import Definitions.hex_21.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetEqChartPointCoset
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_2a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetEqChartPointCosetStatement
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.couplingCoset_eq_chartPointCoset : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ c, cosetOf A (t.m2 + 1) (cpl_lt t μ).le ((St _ (cpl_lt t μ).le).chOf c) (A.pt _ (cpl_lt t μ).le c) = A.yb c) := by sorry
