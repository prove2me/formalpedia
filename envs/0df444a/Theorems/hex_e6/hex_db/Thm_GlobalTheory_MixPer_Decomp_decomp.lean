-- Prove2me | Theorems.hex_e6.hex_db.Thm_GlobalTheory_MixPer_Decomp_decomp
-- name    : GlobalTheory.MixPer.Decomp.decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:49:29.57955+00:00
-- url     : https://prove2.me/theorems/e6db4714-81e0-5f3f-8f61-a49f76e35343
-- title:
--   Decomp: decomp
-- statement:
--   The Decomp construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentFourierJacobiGroupStructure.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentFourierJacobiGroupStructure.lean#L18-L21

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)

theorem GlobalTheory.MixPer.Decomp.decomp {k : ℕ} (Z : Mx D S.rank k) :
    Z = d.jX ⬝ (d.pX ⬝ Z) + d.j0 ⬝ (d.p0 ⬝ Z) + d.jY ⬝ (d.pY ⬝ Z) := by sorry
