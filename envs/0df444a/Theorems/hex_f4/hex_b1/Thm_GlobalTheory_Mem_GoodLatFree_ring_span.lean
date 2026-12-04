-- Prove2me | Theorems.hex_f4.hex_b1.Thm_GlobalTheory_Mem_GoodLatFree_ring_span
-- name    : GlobalTheory.Mem.GoodLatFree.ring_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:09:48.370332+00:00
-- url     : https://prove2.me/theorems/f4b1e486-2a97-57d7-8da7-d066fbf50c29
-- title:
--   Good Lat Free: ring span
-- statement:
--   The Good Lat Free construction uses the ring span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGoodIntegralFormsLatticeBaseLevel.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGoodIntegralFormsLatticeBaseLevel.lean#L37-L42

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanGoodEqMj
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_ad.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodIntegralFormsLatticeBaseLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GoodLatFree

theorem GlobalTheory.Mem.GoodLatFree.ring_span {L V H : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
    [IsScalarTower (𝓞 L) L V] [AddCommGroup H] [Module ℂ H] {σ : L →+* ℂ}
    (j : V →ₛₗ[σ] H) (X : Set V) (P : Submodule ℂ H) (hX : ∀ x ∈ X, j x ∈ P) : ∀ v ∈ Submodule.span (𝓞 L) X, j v ∈ P := by sorry
