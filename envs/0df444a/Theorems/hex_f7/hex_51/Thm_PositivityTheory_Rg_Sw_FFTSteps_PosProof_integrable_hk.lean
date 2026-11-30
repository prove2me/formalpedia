-- Prove2me | Theorems.hex_f7.hex_51.Thm_PositivityTheory_Rg_Sw_FFTSteps_PosProof_integrable_hk
-- name    : PositivityTheory.Rg.Sw.FFTSteps.PosProof.integrable_hk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T13:10:58.629618+00:00
-- url     : https://prove2.me/theorems/f751e3ac-425b-4fcc-9246-a4e08ae97c59
-- title:
--   Pos Proof: integrable hk
-- statement:
--   The Pos Proof construction uses the integrable hk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/IntegralHkDiag.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/IntegralHkDiag.lean#L44-L50

import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_d3.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_IntegralHkDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Module
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.PosProof

theorem PositivityTheory.Rg.Sw.FFTSteps.PosProof.integrable_hk (k l : ℕ) : Integrable (hk k l) := by sorry
