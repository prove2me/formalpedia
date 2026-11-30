-- Prove2me | Theorems.hex_f5.hex_47.Thm_GlobalTheory_TameIwahori_PermCell_mem_KO_of_val_le
-- name    : GlobalTheory.TameIwahori.PermCell.mem_KO_of_val_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:42:09.243195+00:00
-- url     : https://prove2.me/theorems/f547d4b5-9773-533c-a69f-a052df7323d5
-- title:
--   Perm Cell: mem KO of val le
-- statement:
--   The Perm Cell construction uses the mem KO of val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L17-L20

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriVectorTwoBlockProductPermValueFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.TameIwahori GlobalTheory.TameIwahori.PermCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TameIwahori.PermCell.mem_KO_of_val_le {n : Type} [Fintype n] [DecidableEq n] {g : GL n k}
    (h1 : ∀ i j, valuation k ((g : Matrix n n k) i j) ≤ 1)
    (h2 : ∀ i j, valuation k (((g⁻¹ : GL n k) : Matrix n n k) i j) ≤ 1) : g ∈ KO k n := by sorry
