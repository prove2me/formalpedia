-- Prove2me | Theorems.hex_f2.hex_1d.Thm_GroundTheory_Automorphic_Reduction_exists_isCompact_subset_iff
-- name    : GroundTheory.Automorphic.Reduction.exists_isCompact_subset_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:23.260416+00:00
-- url     : https://prove2.me/theorems/f21d9487-f5e7-5e42-ad04-a95ad9fad983
-- title:
--   Reduction: exists is Compact subset iff
-- statement:
--   The Reduction construction uses the exists is Compact subset iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L318-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L318-L329

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.exists_isCompact_subset_iff {Y : Set (AdelicGLn.AdelicGL K n)}
    (hY : Y ⊆ (normOneGL K n : Set (AdelicGLn.AdelicGL K n))) :
    (∃ C : Set (AdelicGLn.AdelicGL K n), IsCompact C ∧
      Y ⊆ (AdelicGLn.rationalGL K n : Set (AdelicGLn.AdelicGL K n)) * C) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Y, ∀ x : Fin n → K, x ≠ 0 → ε ≤ height g x := by sorry
