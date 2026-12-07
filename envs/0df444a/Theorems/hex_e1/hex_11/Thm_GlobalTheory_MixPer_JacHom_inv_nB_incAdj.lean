-- Prove2me | Theorems.hex_e1.hex_11.Thm_GlobalTheory_MixPer_JacHom_inv_nB_incAdj
-- name    : GlobalTheory.MixPer.JacHom.inv_nB_incAdj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:49:43.54107+00:00
-- url     : https://prove2.me/theorems/e1111d4d-24a7-5c80-b048-0a01207ffae1
-- title:
--   Jac Hom: inv n B inc Adj
-- statement:
--   The Jac Hom construction uses the inv n B inc Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L184-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L184-L192

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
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
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)

theorem GlobalTheory.MixPer.JacHom.inv_nB_incAdj (b : Mx D ρ T₀.rank) :
    mt T (d.nB b)⁻¹ ⬝ d.incAdj S y = d.incAdj S y +
      d.incX S (-((half D • (b ⬝ plus T₀ b)) ⬝ (d.pY ⬝ d.incAdj S y))) +
      d.inc0 S (plus T₀ b ⬝ (d.pY ⬝ d.incAdj S y)) := by sorry
