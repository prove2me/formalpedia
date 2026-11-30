-- Prove2me | Theorems.hex_e3.hex_41.Thm_P2M_PI_VolSemiDirect_W_ratV_add__4ac2373f6299
-- name    : P2M_PI_VolSemiDirect_W_ratV_add__4ac2373f6299
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:27.771102+00:00
-- url     : https://prove2.me/theorems/e341e4c9-7c43-4f58-9331-641d8c9e0d51
-- title:
--   P2 M PI Vol Semi Direct W rat V add  4ac2373f6299: P2 M PI Vol Semi Direct W rat V add  4ac2373f6299
-- statement:
--   The P2 M PI Vol Semi Direct W rat V add  4ac2373f6299 construction uses the P2 M PI Vol Semi Direct W rat V add  4ac2373f6299 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L45-L47

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {σ J P T}
variable (R : Type) [CommRing R] [Algebra F R]

theorem P2M_PI_VolSemiDirect_W_ratV_add__4ac2373f6299 (x y : Fin M → E) :
    ratV (F := F) R (x + y) = ratV (F := F) R x + ratV (F := F) R y := by sorry

alias «PI».«VolSemiDirect».«W».«ratV_add'» := P2M_PI_VolSemiDirect_W_ratV_add__4ac2373f6299
