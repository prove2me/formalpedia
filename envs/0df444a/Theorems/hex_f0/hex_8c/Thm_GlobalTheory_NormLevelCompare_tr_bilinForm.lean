-- Prove2me | Theorems.hex_f0.hex_8c.Thm_GlobalTheory_NormLevelCompare_tr_bilinForm
-- name    : GlobalTheory.NormLevelCompare.tr_bilinForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:09.3545+00:00
-- url     : https://prove2.me/theorems/f08c8ca2-753d-555e-b1e1-4efbdb64af83
-- title:
--   Norm Level Compare: tr bilin Form
-- statement:
--   The Norm Level Compare construction uses the tr bilin Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L142-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L142-L151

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

theorem GlobalTheory.NormLevelCompare.tr_bilinForm (h : LinearMap.BilinForm ℚ V) (x y : A ⊗[ℚ] V) :
    h.baseChange A' (tr e V x) (tr e V y) = e (h.baseChange A x y) := by sorry
