-- Prove2me | Theorems.hex_ed.hex_5d.Thm_P2M_GlobalTheory_RoundEqn_Eff_nsmul__97a49c6739d6
-- name    : P2M_GlobalTheory_RoundEqn_Eff_nsmul__97a49c6739d6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:44:36.883357+00:00
-- url     : https://prove2.me/theorems/ed5d8101-bb46-5b61-8eca-4efd0814d1ee
-- title:
--   P2 M Global Theory Round Eqn Eff nsmul  97a49c6739d6: P2 M Global Theory Round Eqn Eff nsmul  97a49c6739d6
-- statement:
--   The P2 M Global Theory Round Eqn Eff nsmul  97a49c6739d6 construction uses the P2 M Global Theory Round Eqn Eff nsmul  97a49c6739d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RoundedTwistLocalEquationChart.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RoundedTwistLocalEquationChart.lean#L28-L31

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_37.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoundedTwistLocalEquationChart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RoundEqn
open GlobalTheory.Cartier.CartierDiv
variable {X : Scheme.{0}} [IsIntegral X]

theorem P2M_GlobalTheory_RoundEqn_Eff_nsmul__97a49c6739d6 {D : CartierDiv X} (h : D.Eff) (m : ℕ) : (m • D).Eff := by sorry

alias «GlobalTheory».«RoundEqn».«Eff».«nsmul'» := P2M_GlobalTheory_RoundEqn_Eff_nsmul__97a49c6739d6
