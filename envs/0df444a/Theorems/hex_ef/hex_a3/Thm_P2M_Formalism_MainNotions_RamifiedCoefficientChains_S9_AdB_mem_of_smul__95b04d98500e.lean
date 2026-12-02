-- Prove2me | Theorems.hex_ef.hex_a3.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_of_smul__95b04d98500e
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_of_smul__95b04d98500e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:44:12.615226+00:00
-- url     : https://prove2.me/theorems/efa3247d-63b2-58e0-8e25-593d393cd81c
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B mem of smul  95b04d98500e: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B mem of smul  95b04d98500e
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B mem of smul  95b04d98500e construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Ad B mem of smul  95b04d98500e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L174-L179

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
variable {O LL : Type*} [CommRing O] [IsDomain O] [Field LL] [Algebra O LL] [IsFractionRing O LL]
variable {ι : Type*} [Fintype ι]

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_of_smul__95b04d98500e (P : Submodule LL (ι → LL)) {a : O} (ha : a ≠ 0) {y : ι → LL}
    (h : a • y ∈ P) : y ∈ P := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«AdB».«mem_of_smulι» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_of_smul__95b04d98500e
