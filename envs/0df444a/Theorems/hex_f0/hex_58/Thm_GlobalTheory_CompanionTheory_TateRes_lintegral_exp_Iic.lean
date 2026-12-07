-- Prove2me | Theorems.hex_f0.hex_58.Thm_GlobalTheory_CompanionTheory_TateRes_lintegral_exp_Iic
-- name    : GlobalTheory.CompanionTheory.TateRes.lintegral_exp_Iic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:46.449744+00:00
-- url     : https://prove2.me/theorems/f0588db1-77f6-559d-8840-90f9607f7c2e
-- title:
--   Tate Res: lintegral exp Iic
-- statement:
--   The Tate Res construction uses the lintegral exp Iic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L91-L94

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.TateRes.lintegral_exp_Iic (M : ℝ) :
    ∫⁻ z in Set.Iic M, ENNReal.ofReal (Real.exp z) = ENNReal.ofReal (Real.exp M) := by sorry
