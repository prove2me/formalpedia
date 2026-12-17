-- Prove2me | Theorems.hex_e9.hex_d8.Thm_GlobalTheory_T_exists_ordQ_eq_ord_div_of_rational_combination
-- name    : GlobalTheory.T.exists_ordQ_eq_ord_div_of_rational_combination
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:35:21.232962+00:00
-- url     : https://prove2.me/theorems/e9d82f25-633d-506f-87bf-2ebc08ded7f9
-- title:
--   T: exists ord Q eq ord div of rational combination
-- statement:
--   The T construction uses the exists ord Q eq ord div of rational combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrdQEqOrdDivOfRationalCombinationStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrdQEqOrdDivOfRationalCombinationStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrdQEqOrdDivOfRationalCombination
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_4a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrdQEqOrdDivOfRationalCombinationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ordQ_eq_ord_div_of_rational_combination : ∀ {k K : Type} [Field k] [Field K] (c : k →+* K) (φ : K →₀ ℚ), φ 0 = 0 → ∃ (m : ℕ) (g : Kˣ), 0 < m ∧ ∀ E : Place c, E.ordQ φ = (E.ord (g : K) : ℚ) / m := by sorry
