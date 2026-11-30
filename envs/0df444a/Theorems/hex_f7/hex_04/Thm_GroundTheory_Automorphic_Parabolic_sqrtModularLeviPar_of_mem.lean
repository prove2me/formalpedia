-- Prove2me | Theorems.hex_f7.hex_04.Thm_GroundTheory_Automorphic_Parabolic_sqrtModularLeviPar_of_mem
-- name    : GroundTheory.Automorphic.Parabolic.sqrtModularLeviPar_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:58.240872+00:00
-- url     : https://prove2.me/theorems/f7049669-015f-59ce-bc21-267b2a897ebc
-- title:
--   Parabolic: sqrt Modular Levi Par of mem
-- statement:
--   The Parabolic construction uses the sqrt Modular Levi Par of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L201-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L201-L209

import Mathlib
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa MeasureTheory Measure Topology Set ValuativeRel Measures GLnLocal
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ}

theorem GroundTheory.Automorphic.Parabolic.sqrtModularLeviPar_of_mem (h : Refines β γ) (q : leviPar F n β γ)
    (hq : (q : GL (Fin n) F) ∈ unipotentRadical F n γ) : sqrtModularLeviPar F n β γ q = 1 := by sorry
