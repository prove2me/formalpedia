-- Prove2me | Theorems.hex_dc.hex_45.Thm_GlobalTheory_PDA_PDPoly_IsStd_not_isLev
-- name    : GlobalTheory.PDA.PDPoly.IsStd.not_isLev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:10.888726+00:00
-- url     : https://prove2.me/theorems/dc45b0e5-17f6-54a4-8cbe-7eb4c3207e3e
-- title:
--   Is Std: not is Lev
-- statement:
--   The Is Std construction uses the not is Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L192-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L192-L197

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg

theorem GlobalTheory.PDA.PDPoly.IsStd.not_isLev [Nontrivial B] {Q : PDPoly B} {δ : DividedPowers J}
    {η : DividedPowers (Q.ext J)} (h : Q.IsStd δ η) (N : ℕ) : ¬ IsLev η N := by sorry
