-- Prove2me | Theorems.hex_f9.hex_a7.Thm_GlobalTheory_CapAdInv_cap_commute_rt_infGL
-- name    : GlobalTheory.CapAdInv.cap_commute_rt_infGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:06:57.683039+00:00
-- url     : https://prove2.me/theorems/f9a7e5a1-c53c-58f1-bde1-b322d6e4dece
-- title:
--   Cap Ad Inv: cap commute rt inf GL
-- statement:
--   The Cap Ad Inv construction uses the cap commute rt inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CapCommuteRtInfGL.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CapCommuteRtInfGL.lean#L110-L119

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_bf.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QminorSwapAdjacent
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Formalism.REAL
open GlobalTheory GlobalTheory.CapAdInv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CapAdInv.cap_commute_rt_infGL : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (τ : E →+* ℂ) (u : ℂ)
    (y : GL (Fin a) (Cinf E)), Commute (cap (a := a) τ u) (rt E a (infGL E a y)) := by sorry
