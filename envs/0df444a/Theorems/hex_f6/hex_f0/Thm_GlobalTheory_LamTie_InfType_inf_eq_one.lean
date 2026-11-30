-- Prove2me | Theorems.hex_f6.hex_f0.Thm_GlobalTheory_LamTie_InfType_inf_eq_one
-- name    : GlobalTheory.LamTie.InfType.inf_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:25:16.619272+00:00
-- url     : https://prove2.me/theorems/f6f0a385-d5c5-5f8a-aae8-a12ea52c8853
-- title:
--   Inf Type: inf eq one
-- statement:
--   The Inf Type construction uses the inf eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToricLam0HasInfinityTypeConjRatio.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToricLam0HasInfinityTypeConjRatio.lean#L10-L26

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_5e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0HasInfinityTypeConjRatio
import Theorems.hex_07.hex_88.Thm_GlobalTheory_CMVal_TrivOnF_inf_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTie GlobalTheory.LamTie.InfType

theorem GlobalTheory.LamTie.InfType.inf_eq_one {L : Type} [Field L] [NumberField L] [IsTotallyComplex L] {χ : Formalism.L2.Host.HChar L} {n : ℕ} (hn : 0 < n)
    (h : χ.OrderDvd n) (k : Lˣ) : χ.inf k = 1 := by sorry
