-- Prove2me | Theorems.hex_ef.hex_08.Thm_GlobalTheory_CompanionTheory_LFUDom_entries_of_mul_eq
-- name    : GlobalTheory.CompanionTheory.LFUDom.entries_of_mul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:01.468288+00:00
-- url     : https://prove2.me/theorems/ef08e3b1-366a-5c56-aba2-d1dc4c1dc198
-- title:
--   LFUDom: entries of mul eq
-- statement:
--   The LFUDom construction uses the entries of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowRepsDistinctCosets.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowRepsDistinctCosets.lean#L24-L34

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_58.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowRepsDistinctCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.entries_of_mul_eq {K : Matrix (Fin 2) (Fin 2) F} {x y z x' y' z' : F}
    (h : K * !![x', y'; 0, z'] = !![x, y; 0, z]) :
    K 0 0 * x' = x ∧ K 1 0 * x' = 0 ∧ K 0 0 * y' + K 0 1 * z' = y ∧
      K 1 0 * y' + K 1 1 * z' = z := by sorry
