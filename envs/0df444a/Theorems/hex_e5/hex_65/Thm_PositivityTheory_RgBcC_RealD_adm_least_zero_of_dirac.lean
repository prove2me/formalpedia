-- Prove2me | Theorems.hex_e5.hex_65.Thm_PositivityTheory_RgBcC_RealD_adm_least_zero_of_dirac
-- name    : PositivityTheory.RgBcC.RealD.adm_least_zero_of_dirac
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:12:36.471048+00:00
-- url     : https://prove2.me/theorems/e5653c7c-1df2-5ee8-b16f-c36dd60b9eff
-- title:
--   Real D: adm least zero of dirac
-- statement:
--   The Real D construction uses the adm least zero of dirac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/DiracOfDiracZeroModule.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/DiracOfDiracZeroModule.lean#L41-L53

import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_ef.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracOfDiracZeroModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open PositivityTheory.RgBcC.Real
variable {n : ℕ}

theorem PositivityTheory.RgBcC.RealD.adm_least_zero_of_dirac (hN : SecondTypeWeightsShorter) (hD : DiracInequalityWithoutSplitComponent) (hH : LemmaHT) : AdmLeast0 := by sorry
