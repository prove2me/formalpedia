-- Prove2me | Theorems.hex_fb.hex_aa.Thm_GlobalTheory_EisDist_dist_sel
-- name    : GlobalTheory.EisDist.dist_sel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:53.186974+00:00
-- url     : https://prove2.me/theorems/fbaaa6aa-264e-5bae-b033-eb3f43345859
-- title:
--   Eis Dist: dist sel
-- statement:
--   The Eis Dist construction uses the dist sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L95-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L95-L143

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist

theorem GlobalTheory.EisDist.dist_sel {α : Type} [AddCommMonoid α] (p M : ℕ) (hp : 0 < p) (hM : 0 < M) (A a : ℤ) (f : α) :
    ∑ i ∈ range p, (if A ≡ a + M * i [ZMOD ((p * M : ℕ) : ℤ)] then f else 0) =
      if A ≡ a [ZMOD M] then f else 0 := by sorry
