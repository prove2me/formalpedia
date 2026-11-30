-- Prove2me | Theorems.hex_f2.hex_bd.Thm_GlobalTheory_CentValHom_eq_diagonal_of_commute
-- name    : GlobalTheory.CentValHom.eq_diagonal_of_commute
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:10.258307+00:00
-- url     : https://prove2.me/theorems/f2bd55df-dd83-4501-8726-9d91561b3010
-- title:
--   Cent Val Hom: eq diagonal of commute
-- statement:
--   The Cent Val Hom construction uses the eq diagonal of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerBoundedValuationKernel.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerBoundedValuationKernel.lean#L11-L22

import Mathlib
import Definitions.hex_ea.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsC
import Definitions.hex_75.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped Classical
open GlobalTheory GlobalTheory.CentValHom

theorem GlobalTheory.CentValHom.eq_diagonal_of_commute {F : Type*} [Field F] {n : ℕ} (lam : Fin n → F)
    (hlam : Function.Injective lam) (W : Matrix (Fin n) (Fin n) F)
    (h : W * diagonal lam = diagonal lam * W) : W = diagonal (fun i => W i i) := by sorry
