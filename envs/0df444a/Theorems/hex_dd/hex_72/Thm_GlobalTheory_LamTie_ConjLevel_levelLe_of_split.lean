-- Prove2me | Theorems.hex_dd.hex_72.Thm_GlobalTheory_LamTie_ConjLevel_levelLe_of_split
-- name    : GlobalTheory.LamTie.ConjLevel.levelLe_of_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:24:30.854405+00:00
-- url     : https://prove2.me/theorems/dd722bcf-c945-50af-9673-a0af924f8161
-- title:
--   Conj Level: level Le of split
-- statement:
--   The Conj Level construction uses the level Le of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelLeConjugateSplit.lean#L55-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelLeConjugateSplit.lean#L55-L97

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPair
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeConjugateSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler GlobalTheory.CMVal.Euler.SplitPair
open GlobalTheory GlobalTheory.LamTie GlobalTheory.LamTie.ConjLevel
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LamTie.ConjLevel.levelLe_of_split [IsCMField E] {χ : HChar E} (hF : TrivOnF χ) {v : HeightOneSpectrum (OF E)} (hs : Splits v)
    {P P' : HeightOneSpectrum (𝓞 E)} (hP : Over P v) (hP' : Over P' v) {n : ℕ} (hn : LevelLe χ P n) : LevelLe χ P' n := by sorry
