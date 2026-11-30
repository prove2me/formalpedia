-- Prove2me | Theorems.hex_ff.hex_54.Thm_GroundTheory_Automorphic_Reduction_isCompact_torusBox
-- name    : GroundTheory.Automorphic.Reduction.isCompact_torusBox
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:21.528107+00:00
-- url     : https://prove2.me/theorems/ff54284f-3a58-57cd-9739-42889a8ae764
-- title:
--   Reduction: is Compact torus Box
-- statement:
--   The Reduction construction uses the is Compact torus Box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L164-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean#L164-L175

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

theorem GroundTheory.Automorphic.Reduction.isCompact_torusBox {L U : ℝ} (hL : 0 < L) :
    IsCompact ((fun r : Fin n → {r : ℝ // 0 < r} =>
      diagUnits n (fun i => posIdele (K := K) (r i).1 (r i).2)) ''
        (Set.pi univ fun _ => {r : {r : ℝ // 0 < r} | r.1 ∈ Icc L U})) := by sorry
