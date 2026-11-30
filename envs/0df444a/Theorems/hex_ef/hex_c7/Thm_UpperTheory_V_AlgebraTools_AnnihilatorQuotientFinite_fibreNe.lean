-- Prove2me | Theorems.hex_ef.hex_c7.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_fibreNe
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.fibreNe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:13:27.018047+00:00
-- url     : https://prove2.me/theorems/efc75ac3-8bbc-4a97-bf93-6b667788a9dc
-- title:
--   Annihilator Quotient Finite: fibre Ne
-- statement:
--   The Annihilator Quotient Finite construction uses the fibre Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/FibreNe.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/FibreNe.lean#L6-L30

import Mathlib
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Definitions.hex_d5.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_FibreNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.fibreNe :
    ∀ {T K M : Type*} [CommRing T] [Field K] [Algebra T K] [AddCommGroup M] [Module T M] [Module.Finite T M] [FaithfulSMul T M], Nontrivial (K ⊗[T] M) := by sorry
