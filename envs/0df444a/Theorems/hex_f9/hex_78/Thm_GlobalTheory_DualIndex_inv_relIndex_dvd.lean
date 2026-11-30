-- Prove2me | Theorems.hex_f9.hex_78.Thm_GlobalTheory_DualIndex_inv_relIndex_dvd
-- name    : GlobalTheory.DualIndex.inv_relIndex_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:31:09.2871+00:00
-- url     : https://prove2.me/theorems/f978dec4-8dc8-4503-9960-afb6543760a1
-- title:
--   Dual Index: inv rel Index dvd
-- statement:
--   The Dual Index construction uses the inv rel Index dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGramDetEqIndex.lean#L18-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGramDetEqIndex.lean#L18-L72

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGramDetEqIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.DualIndex

theorem GlobalTheory.DualIndex.inv_relIndex_dvd {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F))
    (K : AddSubgroup F) (hK : ∀ f ∈ K, ∀ i ∈ I, i • f ∈ (1 : Submodule (𝓞 F) F)) :
    (1 : Submodule (𝓞 F) F).toAddSubgroup.relIndex K ∣ I.toAddSubgroup.index := by sorry
