-- Prove2me | Theorems.hex_e9.hex_30.Thm_GlobalTheory_CompanionTheory_SatakeTyping_cpow_eq_sqrt_pow
-- name    : GlobalTheory.CompanionTheory.SatakeTyping.cpow_eq_sqrt_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:27.244073+00:00
-- url     : https://prove2.me/theorems/e930bb17-795d-55ef-9f5e-0b792214b443
-- title:
--   Satake Typing: cpow eq sqrt pow
-- statement:
--   The Satake Typing construction uses the cpow eq sqrt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean#L225-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean#L225-L234

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_2c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
  GroundTheory.Automorphic.GLnLocal PositivityTheory.JacquetShalikaLocal Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeTyping
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.CompanionTheory.SatakeTyping.cpow_eq_sqrt_pow (q : ℕ) {n r : ℕ} (hr : r ≤ n) :
    (q : ℂ) ^ (((r : ℂ) * ((n : ℂ) - r)) / 2) =
      ((NNReal.sqrt (q : NNReal) : ℝ) : ℂ) ^ (r * (n - r)) := by sorry
