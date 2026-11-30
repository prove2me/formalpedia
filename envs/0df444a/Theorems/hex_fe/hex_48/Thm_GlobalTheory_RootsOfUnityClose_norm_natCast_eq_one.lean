-- Prove2me | Theorems.hex_fe.hex_48.Thm_GlobalTheory_RootsOfUnityClose_norm_natCast_eq_one
-- name    : GlobalTheory.RootsOfUnityClose.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:03:22.0586+00:00
-- url     : https://prove2.me/theorems/fe487107-10c7-482d-82f9-dfeb8227641e
-- title:
--   Roots Of Unity Close: norm nat Cast eq one
-- statement:
--   The Roots Of Unity Close construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfPowEqOneOfNormSubLtOne.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfPowEqOneOfNormSubLtOne.lean#L33-L37

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_78.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfPowEqOneOfNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RootsOfUnityClose

theorem GlobalTheory.RootsOfUnityClose.norm_natCast_eq_one {l : ℕ} [Fact l.Prime] {m : ℕ} (h : ¬ l ∣ m) :
    ‖(m : PadicAlgCl l)‖ = 1 := by sorry
