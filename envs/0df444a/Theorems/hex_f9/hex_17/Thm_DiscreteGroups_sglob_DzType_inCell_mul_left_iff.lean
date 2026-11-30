-- Prove2me | Theorems.hex_f9.hex_17.Thm_DiscreteGroups_sglob_DzType_inCell_mul_left_iff
-- name    : DiscreteGroups.sglob.DzType.inCell_mul_left_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:43:38.10764+00:00
-- url     : https://prove2.me/theorems/f917abfa-b625-5e71-b9ca-2e701889bbe3
-- title:
--   Dz Type: in Cell mul left iff
-- statement:
--   The Dz Type construction uses the in Cell mul left iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InCellMulRightIff.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InCellMulRightIff.lean#L13-L22

import Mathlib
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}

theorem DiscreteGroups.sglob.DzType.inCell_mul_left_iff (p₀ : parab k (eOne m)) (g : GL (Fin m) k) :
    InCell S ((p₀ : GL (Fin m) k) * g) ↔ InCell S g := by sorry
