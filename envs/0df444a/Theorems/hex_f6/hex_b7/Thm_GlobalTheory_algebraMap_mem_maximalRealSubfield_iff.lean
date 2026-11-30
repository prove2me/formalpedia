-- Prove2me | Theorems.hex_f6.hex_b7.Thm_GlobalTheory_algebraMap_mem_maximalRealSubfield_iff
-- name    : GlobalTheory.algebraMap_mem_maximalRealSubfield_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:06:18.380181+00:00
-- url     : https://prove2.me/theorems/f6b795e6-cfe8-55a6-930a-49ed2f678171
-- title:
--   Global Theory: algebra Map mem maximal Real Subfield iff
-- statement:
--   The Global Theory construction uses the algebra Map mem maximal Real Subfield iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraMapMemMaximalRealSubfieldIff.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraMapMemMaximalRealSubfieldIff.lean#L8-L20

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraMapMemMaximalRealSubfieldIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open GlobalTheory

theorem GlobalTheory.algebraMap_mem_maximalRealSubfield_iff {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (x : K) :
    algebraMap K L x ∈ maximalRealSubfield L ↔ x ∈ maximalRealSubfield K := by sorry
