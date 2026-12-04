-- Prove2me | Theorems.hex_ee.hex_11.Thm_GlobalTheory_UnipMean_IsDualPair_levi_unitary
-- name    : GlobalTheory.UnipMean.IsDualPair.levi_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:35:23.941457+00:00
-- url     : https://prove2.me/theorems/ee11488a-ad93-582d-93c4-f191668d54df
-- title:
--   Is Dual Pair: levi unitary
-- statement:
--   The Is Dual Pair construction uses the levi unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean#L277-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean#L277-L284

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} (W : HSp D) {s : ℕ}
variable {W}
variable {C C' : Matrix (Fin W.rank) (Fin s) D.host.E} {L B : Matrix (Fin s) (Fin W.rank) D.host.E}

theorem GlobalTheory.UnipMean.IsDualPair.levi_unitary (h : IsDualPair W C C' L B) {t t' : D.host.E} (ht : star t = t) (ht' : star t' = t')
    (htt : t * t' = 1) : (levi t t' (C * L) (C' * B))ᴴ * (W.gram * levi t t' (C * L) (C' * B)) = W.gram := by sorry
