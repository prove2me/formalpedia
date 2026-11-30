-- Prove2me | Theorems.hex_ec.hex_4f.Thm_GroundTheory_Automorphic_GodementJacquet_modularCharacter_leviDiag
-- name    : GroundTheory.Automorphic.GodementJacquet.modularCharacter_leviDiag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:17:26.739051+00:00
-- url     : https://prove2.me/theorems/ec4fe4b5-4dc0-5423-a3c9-ce88d94e59bd
-- title:
--   Godement Jacquet: modular Character levi Diag
-- statement:
--   The Godement Jacquet construction uses the modular Character levi Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L77-L87

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.GodementJacquet.modularCharacter_leviDiag (μ : Fin n → ℤ) :
    Measure.modularCharacter (leviIncl (leviDiag (F := F) β μ)) =
      ∏ s : {ij : Fin n × Fin n // β ij.1 < β ij.2},
        LocalField.modulus ((uniformizer F : F) ^ μ s.1.1) /
          LocalField.modulus ((uniformizer F : F) ^ μ s.1.2) := by sorry
