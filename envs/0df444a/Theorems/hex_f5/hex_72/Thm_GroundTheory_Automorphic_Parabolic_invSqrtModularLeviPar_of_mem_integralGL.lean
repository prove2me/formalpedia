-- Prove2me | Theorems.hex_f5.hex_72.Thm_GroundTheory_Automorphic_Parabolic_invSqrtModularLeviPar_of_mem_integralGL
-- name    : GroundTheory.Automorphic.Parabolic.invSqrtModularLeviPar_of_mem_integralGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:28.439876+00:00
-- url     : https://prove2.me/theorems/f5729c2a-1796-5877-975b-50b4e1cee8b6
-- title:
--   Parabolic: inv Sqrt Modular Levi Par of mem integral GL
-- statement:
--   The Parabolic construction uses the inv Sqrt Modular Levi Par of mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L252-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L252-L256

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
variable {β γ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem GroundTheory.Automorphic.Parabolic.invSqrtModularLeviPar_of_mem_integralGL (q : leviPar F n β γ)
    (hq : (q : GL (Fin n) F) ∈ integralGL F n) : invSqrtModularLeviPar F n β γ q = 1 := by sorry
