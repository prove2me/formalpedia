-- Prove2me | Theorems.hex_e9.hex_a6.Thm_Formalism_MainNotions_TestSideCounting_mem_Hd_iff
-- name    : Formalism.MainNotions.TestSideCounting.mem_Hd_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:53:21.386134+00:00
-- url     : https://prove2.me/theorems/e9a64525-f967-5b0f-b054-74d546359e1e
-- title:
--   Test Side Counting: mem Hd iff
-- statement:
--   The Test Side Counting construction uses the mem Hd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/MemHdIff.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/MemHdIff.lean#L51-L62

import Definitions.hex_bf.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosDef
import Definitions.hex_67.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_MemHdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)

theorem Formalism.MainNotions.TestSideCounting.mem_Hd_iff {K : Type} [CommRing K] {k d : ℕ} (P : MvPolynomial (Fin k) K) :
    P ∈ Hd K k d ↔ P ∈ homogeneousSubmodule (Fin k) K d := by sorry
