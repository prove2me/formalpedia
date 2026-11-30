-- Prove2me | Theorems.hex_fd.hex_75.Thm_P2M_GlobalTheory_DualIndex_dual_relIndex_dvd__157a9fe58fe9
-- name    : P2M_GlobalTheory_DualIndex_dual_relIndex_dvd__157a9fe58fe9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:27:58.163625+00:00
-- url     : https://prove2.me/theorems/fd75d4e1-29fb-58e6-9d12-f152d9e15213
-- title:
--   P2 M Global Theory Dual Index dual rel Index dvd  157a9fe58fe9: P2 M Global Theory Dual Index dual rel Index dvd  157a9fe58fe9
-- statement:
--   The P2 M Global Theory Dual Index dual rel Index dvd  157a9fe58fe9 construction uses the P2 M Global Theory Dual Index dual rel Index dvd  157a9fe58fe9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGramDetEqIndex.lean#L135-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGramDetEqIndex.lean#L135-L140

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
variable {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (B : LinearMap.BilinForm F V)

theorem P2M_GlobalTheory_DualIndex_dual_relIndex_dvd__157a9fe58fe9 {M L : Submodule (𝓞 F) V} (h : M ≤ L) (hL : L.FG) :
    (B.dualSubmodule L).toAddSubgroup.relIndex (B.dualSubmodule M).toAddSubgroup ∣
    M.toAddSubgroup.relIndex L.toAddSubgroup := by sorry

alias «GlobalTheory».«DualIndex».«dual_relIndex_dvd'» := P2M_GlobalTheory_DualIndex_dual_relIndex_dvd__157a9fe58fe9
