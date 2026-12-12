-- Prove2me | Theorems.hex_f6.hex_c3.Thm_GlobalTheory_PolFan_LinOn_fineMean_eval
-- name    : GlobalTheory.PolFan.LinOn.fineMean_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:26:52.819833+00:00
-- url     : https://prove2.me/theorems/f6c3d7cf-b14c-5a76-967c-b36b73a4c726
-- title:
--   Lin On: fine Mean eval
-- statement:
--   The Lin On construction uses the fine Mean eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearOnIsFineOfLinearOnPolarisationBaseFunction.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearOnIsFineOfLinearOnPolarisationBaseFunction.lean#L58-L61

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearOnIsFineOfLinearOnPolarisationBaseFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.LinOn
variable {X : Type} [AddCommGroup X] {m : ℕ}
variable (M : ℕ) {k : ℕ} {s : (Fin k → ℤ) →ₗ[ℤ] X}

theorem GlobalTheory.PolFan.LinOn.fineMean_eval [Module.Finite ℤ X] (hs : Function.Surjective s) (B : X → X → ℝ) :
    (fineMean M).eval X B = (((M : ℝ) + 1) ^ k)⁻¹ * ∑ y, classMin M (rd s B) y - B 0 0 := by sorry
