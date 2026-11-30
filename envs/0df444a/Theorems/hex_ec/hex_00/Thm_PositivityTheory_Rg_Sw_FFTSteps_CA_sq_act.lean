-- Prove2me | Theorems.hex_ec.hex_00.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_sq_act
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.sq_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:16:18.712084+00:00
-- url     : https://prove2.me/theorems/ec007245-8098-557b-8cf1-ef79f04ec851
-- title:
--   CA: sq act
-- statement:
--   The CA construction uses the sq act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L79-L83

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.sq_act (u : Matrix (Fin m) (Fin m) ℂ) (hu : uᴴ * u = 1) (x : Fin m → Fin n → ℂ) : sq (act u x) = sq x := by sorry
