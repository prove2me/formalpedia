-- Prove2me | Theorems.hex_ed.hex_28.Thm_GlobalTheory_CompanionTheory_TwistNorm_isNormalised_rank_zero
-- name    : GlobalTheory.CompanionTheory.TwistNorm.isNormalised_rank_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:15:13.366517+00:00
-- url     : https://prove2.me/theorems/ed2829e8-bad3-5203-979d-e58ff8f6ae43
-- title:
--   Twist Norm: is Normalised rank zero
-- statement:
--   The Twist Norm construction uses the is Normalised rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalEqTwistNormalised.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalEqTwistNormalised.lean#L21-L22

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterPrescribedCentre
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0
import Definitions.hex_d9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalEqTwistNormalised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec GlobalTheory.UnitaryBC PositivityTheory.PRW.GKD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistNorm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.TwistNorm.isNormalised_rank_zero (π : CuspSub E 0) : IsNormalised π := by sorry
