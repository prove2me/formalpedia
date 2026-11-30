-- Prove2me | Theorems.hex_f6.hex_aa.Thm_UpperTheory_V_AlgebraTools_permCard
-- name    : UpperTheory.V.AlgebraTools.permCard
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:00:43.473126+00:00
-- url     : https://prove2.me/theorems/f6aa50a9-d916-4f86-b884-44bb229771f6
-- title:
--   Algebra Tools: perm Card
-- statement:
--   The Algebra Tools construction uses the perm Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwPermCard.lean#L136-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwPermCard.lean#L136-L159

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_f7.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleOrbit
import Definitions.hex_e2.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwLenStep
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_8e.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwPermCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.AlgebraTools.PermCard

theorem UpperTheory.V.AlgebraTools.permCard :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ) (w : Equiv.Perm (Fin n)), (MulAction.orbit (iwC k n C) ((pm k n w : GL (Fin n) k) : GL (Fin n) k ⧸ iwC k n C)).ncard = resCard k ^ invLen w := by sorry
