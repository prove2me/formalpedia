-- Prove2me | Theorems.hex_e2.hex_4a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_infAt_entry_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_norm_infAt_entry_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:12:53.377152+00:00
-- url     : https://prove2.me/theorems/e24a1ab3-464b-500a-ae8f-a429ee55b17f
-- title:
--   Cuspidal Spectrum: exists norm inf At entry le
-- statement:
--   The Cuspidal Spectrum construction uses the exists norm inf At entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean#L60-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean#L60-L88

import Mathlib
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_norm_infAt_entry_le {S : Set (AdelicGLn.AdelicGL K n)} (hS : IsCompact S) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ g ∈ S, ∀ w : InfinitePlace K, ∀ i j : Fin n,
      ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ β := by sorry
