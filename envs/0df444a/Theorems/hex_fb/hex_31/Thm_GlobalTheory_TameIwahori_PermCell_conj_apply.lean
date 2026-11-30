-- Prove2me | Theorems.hex_fb.hex_31.Thm_GlobalTheory_TameIwahori_PermCell_conj_apply
-- name    : GlobalTheory.TameIwahori.PermCell.conj_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:54:28.710189+00:00
-- url     : https://prove2.me/theorems/fb3121af-7e2a-5363-88b8-312d804edfbc
-- title:
--   Perm Cell: conj apply
-- statement:
--   The Perm Cell construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L67-L72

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

theorem GlobalTheory.TameIwahori.PermCell.conj_apply {N : ℕ} (w : Equiv.Perm (Fin N)) (X : GL (Fin N) k) (p q : Fin N) :
    (((GlobalTheory.Parabolic.permGL k w)⁻¹ * X * GlobalTheory.Parabolic.permGL k w : GL (Fin N) k) :
      Matrix (Fin N) (Fin N) k) p q = (X : Matrix (Fin N) (Fin N) k) (w p) (w q) := by sorry
