-- Prove2me | Theorems.hex_ff.hex_18.Thm_GlobalTheory_CompanionTheory_Latexp_detModule_tor_one
-- name    : GlobalTheory.CompanionTheory.Latexp.detModule_tor_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:14.809249+00:00
-- url     : https://prove2.me/theorems/ff18a4c3-0727-5dbe-a64c-4608c4c4642b
-- title:
--   Latexp: det Module tor one
-- statement:
--   The Latexp construction uses the det Module tor one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExponentMemFinset.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExponentMemFinset.lean#L11-L17

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentMemFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Latexp
open GroundTheory.Automorphic.Reduction

theorem GlobalTheory.CompanionTheory.Latexp.detModule_tor_one (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (detModule K n (PositivityTheory.Rg.Rs.An.tor K fun _ : Fin n => (1 : ℝ)) : ℝ)
      = Real.exp ((n : ℝ) * (Module.finrank ℚ K : ℝ)) := by sorry
