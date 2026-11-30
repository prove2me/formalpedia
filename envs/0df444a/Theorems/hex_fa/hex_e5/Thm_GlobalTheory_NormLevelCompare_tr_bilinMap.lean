-- Prove2me | Theorems.hex_fa.hex_e5.Thm_GlobalTheory_NormLevelCompare_tr_bilinMap
-- name    : GlobalTheory.NormLevelCompare.tr_bilinMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:14.886261+00:00
-- url     : https://prove2.me/theorems/fae5264c-4826-550e-a339-d90d886999db
-- title:
--   Norm Level Compare: tr bilin Map
-- statement:
--   The Norm Level Compare construction uses the tr bilin Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L131-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L131-L140

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {A A' : Type} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A'] (e : A ≃ₐ[ℚ] A')
variable {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']

theorem GlobalTheory.NormLevelCompare.tr_bilinMap (h : LinearMap.BilinMap ℚ V V') (x y : A ⊗[ℚ] V) :
    h.baseChange A' (tr e V x) (tr e V y) = tr e V' (h.baseChange A x y) := by sorry
