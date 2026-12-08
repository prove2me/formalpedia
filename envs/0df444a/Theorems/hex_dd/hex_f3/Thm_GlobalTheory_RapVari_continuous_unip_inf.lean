-- Prove2me | Theorems.hex_dd.hex_f3.Thm_GlobalTheory_RapVari_continuous_unip_inf
-- name    : GlobalTheory.RapVari.continuous_unip_inf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:04:19.604094+00:00
-- url     : https://prove2.me/theorems/ddf3e201-df63-54e2-bad5-72aaf5633a2e
-- title:
--   Rap Vari: continuous unip inf
-- statement:
--   The Rap Vari construction uses the continuous unip inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeSmoothVariationAlongBoundedUnipotent.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeSmoothVariationAlongBoundedUnipotent.lean#L32-L40

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeLeOfBoundOnFiniteDirectionsStatement
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentConjConeDiagonalBoundStatement
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSubLeOfLieDerivativeUnipotentSegmentStatement
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
import Definitions.hex_ac.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeSmoothVariationAlongBoundedUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
noncomputable section
open GlobalTheory GlobalTheory.RapVari
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RapVari.continuous_unip_inf {r : ℕ} :
    Continuous (fun x : BlockIx a r → Cinf E => (unip x : GL (Fin a) (Cinf E))) := by sorry
