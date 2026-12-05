-- Prove2me | Theorems.hex_fa.hex_f0.Thm_P2M_GlobalTheory_Mem_R3_LevelsFace_level_ext___7ffcf4296f14
-- name    : P2M_GlobalTheory_Mem_R3_LevelsFace_level_ext___7ffcf4296f14
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:46.873977+00:00
-- url     : https://prove2.me/theorems/faf0142e-176a-5c69-9ed0-15f17eb013dc
-- title:
--   P2 M Global Theory Mem R3 Levels Face level ext   7ffcf4296f14: P2 M Global Theory Mem R3 Levels Face level ext   7ffcf4296f14
-- statement:
--   The P2 M Global Theory Mem R3 Levels Face level ext   7ffcf4296f14 construction uses the P2 M Global Theory Mem R3 Levels Face level ext   7ffcf4296f14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnFaceLevelsBaseLevelSymmetricLevel.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnFaceLevelsBaseLevelSymmetricLevel.lean#L11-L17

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnFaceLevelsBaseLevelSymmetricLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LevelsFace

theorem P2M_GlobalTheory_Mem_R3_LevelsFace_level_ext___7ffcf4296f14 {E : Type} [Field E] [NumberField E] {Pg : Finset (Pl E)} {r : ℕ} {L L' : LevelP Pg r ℂ}
    (h : ∀ g, g ∈ L.H ↔ g ∈ L'.H) (h' : ∀ g hg hg', L.chi ⟨g, hg⟩ = L'.chi ⟨g, hg'⟩) : L = L' := by sorry

alias «GlobalTheory».«Mem».«R3».«LevelsFace».«level_ext'₂» := P2M_GlobalTheory_Mem_R3_LevelsFace_level_ext___7ffcf4296f14
