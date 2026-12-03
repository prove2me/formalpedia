-- Prove2me | Theorems.hex_e5.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_WMem_transv_det_one
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.WMem.transv_det_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T03:55:52.431805+00:00
-- url     : https://prove2.me/theorems/e5d45b52-3348-55cc-8798-6678110a7179
-- title:
--   WMem: transv det one
-- statement:
--   The WMem construction uses the transv det one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentArithVarietyFirst.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentArithVarietyFirst.lean#L33-L45

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_54.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatementStatement
import Definitions.hex_f2.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbitStatement
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_65.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirst
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.WMem
variable {N j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.WMem.transv_det_one {ca cb : Fin N} (hc : (cb : ℕ) = ca + 1) (t : ℂ) :
    (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ).det = 1 := by sorry
