-- Prove2me | Theorems.hex_f3.hex_41.Thm_GlobalTheory_Mean4O_CalcModel_diag_zero_of_int
-- name    : GlobalTheory.Mean4O.CalcModel.diag_zero_of_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:39.378563+00:00
-- url     : https://prove2.me/theorems/f3415214-d61f-586c-ba47-cfecb8315571
-- title:
--   Calc Model: diag zero of int
-- statement:
--   The Calc Model construction uses the diag zero of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L31-L46

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CalcModel

theorem GlobalTheory.Mean4O.CalcModel.diag_zero_of_int {J : Type} [Fintype J] {m : ℕ} (G : MultilinearMap ℝ (fun _ : Fin m => J → ℝ) ℝ)
    (h : ∀ n : J → ℤ, G (fun _ j => (n j : ℝ)) = 0) (a : J → ℝ) : G (fun _ => a) = 0 := by sorry
