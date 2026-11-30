-- Prove2me | Theorems.hex_f2.hex_1e.Thm_GlobalTheory_LvT_KerLat_frame_ker_decomp
-- name    : GlobalTheory.LvT.KerLat.frame_ker_decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:40:52.231172+00:00
-- url     : https://prove2.me/theorems/f21e45e7-818b-5538-9b9a-a1eb49c05d85
-- title:
--   Ker Lat: frame ker decomp
-- statement:
--   The Ker Lat construction uses the frame ker decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L399-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L399-L468

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.BasicNotions
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.KerLat.frame_ker_decomp (hn : 0 < n) (p : LocF.PP Lc n) (h : GL (Fin n) Lc.K)
    (hh : ∀ x, (h : Matrix (Fin n) (Fin n) Lc.K).mulVec x ∈ p.ker ↔ x ∈ Lc.std n) :
    ∃ (h₁ : GL (Fin n) Lc.K) (k : GL (Fin n) Lc.O), Lc.IsFrame n h₁ p.1.L ∧
      h = h₁ * (dq Lc.K hn (Units.mk0 _ Lc.q_ne) * Matrix.GeneralLinearGroup.map Lc.O.subtype k) := by sorry
