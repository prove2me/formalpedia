-- Prove2me | Theorems.hex_ed.hex_39.Thm_GlobalTheory_KapOrb_mulVec_mem_of_mem_GLint
-- name    : GlobalTheory.KapOrb.mulVec_mem_of_mem_GLint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:01:10.76946+00:00
-- url     : https://prove2.me/theorems/ed39df9f-5380-5368-a09e-e84129c8a6c5
-- title:
--   Kap Orb: mul Vec mem of mem GLint
-- statement:
--   The Kap Orb construction uses the mul Vec mem of mem GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackOfTranslatedStandardLatticeMulIntegralGL.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackOfTranslatedStandardLatticeMulIntegralGL.lean#L14-L18

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_4f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackOfTranslatedStandardLatticeMulIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
open GlobalTheory GlobalTheory.KapOrb

theorem GlobalTheory.KapOrb.mulVec_mem_of_mem_GLint {L : Type} [Field L] {n : ℕ} {O : Subring L} {k : GL (Fin n) L}
    (hk : k ∈ GLint (Fin n) O) {v : Fin n → L} (hv : ∀ i, v i ∈ O) (i : Fin n) :
    ((k : Matrix (Fin n) (Fin n) L) *ᵥ v) i ∈ O := by sorry
