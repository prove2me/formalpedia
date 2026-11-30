-- Prove2me | Theorems.hex_fc.hex_25.Thm_GlobalTheory_RegSS_IdemTorus_tmul_right_injective
-- name    : GlobalTheory.RegSS.IdemTorus.tmul_right_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:03:48.938358+00:00
-- url     : https://prove2.me/theorems/fc25ed6d-7b90-5403-bdcc-0126c4dfbafc
-- title:
--   Idem Torus: tmul right injective
-- statement:
--   The Idem Torus construction uses the tmul right injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusOfIdempotentFamily.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusOfIdempotentFamily.lean#L108-L113

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
variable {F E : Type} [Field F] [CommRing E] [Algebra F E] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.RegSS.IdemTorus.tmul_right_injective {e : E} (he : e ≠ 0) (R : Type) [CommRing R] [Algebra F R] :
    Function.Injective (fun x : R => e ⊗ₜ[F] x) := by sorry
