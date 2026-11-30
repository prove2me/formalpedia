-- Prove2me | Theorems.hex_f1.hex_63.Thm_GlobalTheory_LamTie_ConjLevel_exists_cong
-- name    : GlobalTheory.LamTie.ConjLevel.exists_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:50:08.620242+00:00
-- url     : https://prove2.me/theorems/f163a6bd-9317-545b-99eb-94d05608b81c
-- title:
--   Conj Level: exists cong
-- statement:
--   The Conj Level construction uses the exists cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelLeConjugateSplit.lean#L27-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelLeConjugateSplit.lean#L27-L53

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPair
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeConjugateSplit
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_CMVal_OrderUnits_exists_cong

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

theorem GlobalTheory.LamTie.ConjLevel.exists_cong [IsCMField E] {v : HeightOneSpectrum (OF E)} (hs : Splits v) {P : HeightOneSpectrum (𝓞 E)}
    (hP : Over P v) (m : ℕ) (z : P.adicCompletion E) (hz : Valued.v z ≤ 1) :
    ∃ a : OF E, Valued.v (iota a P - z) ≤ WithZero.exp (-(m : ℤ)) := by sorry
