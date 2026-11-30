-- Prove2me | Theorems.hex_f7.hex_d4.Thm_GlobalTheory_FlatLocCompl_mem_pow_smul_top_self_iff
-- name    : GlobalTheory.FlatLocCompl.mem_pow_smul_top_self_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:24:12.548469+00:00
-- url     : https://prove2.me/theorems/f7d46b5d-0fb3-4244-8c8d-6a6cdd5f9f23
-- title:
--   Flat Loc Compl: mem pow smul top self iff
-- statement:
--   The Flat Loc Compl construction uses the mem pow smul top self iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatOverProductPowerSeriesRing.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatOverProductPowerSeriesRing.lean#L18-L20

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatOverProductPowerSeriesRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.FlatLocCompl

theorem GlobalTheory.FlatLocCompl.mem_pow_smul_top_self_iff {R : Type} [CommRing R] (r : R) (k : ℕ) (z : R) :
    z ∈ ((Ideal.span {r}) ^ k • ⊤ : Submodule R R) ↔ z ∈ Ideal.span {r ^ k} := by sorry
