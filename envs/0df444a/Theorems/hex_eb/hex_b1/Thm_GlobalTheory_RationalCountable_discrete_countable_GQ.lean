-- Prove2me | Theorems.hex_eb.hex_b1.Thm_GlobalTheory_RationalCountable_discrete_countable_GQ
-- name    : GlobalTheory.RationalCountable.discrete_countable_GQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:54:27.626417+00:00
-- url     : https://prove2.me/theorems/ebb14050-2304-52a6-ba22-b48965670ce8
-- title:
--   Rational Countable: discrete countable GQ
-- statement:
--   The Rational Countable construction uses the discrete countable GQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiscreteCountableGQ.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiscreteCountableGQ.lean#L18-L21

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_1d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteCountableGQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.RationalCountable
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.RationalCountable.discrete_countable_GQ :
    ∀ (D : D7) (V : HSp D), DiscreteTopology (GQ V) ∧ Countable (GQ V) := by sorry
