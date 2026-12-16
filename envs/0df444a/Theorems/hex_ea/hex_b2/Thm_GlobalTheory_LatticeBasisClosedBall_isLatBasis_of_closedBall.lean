-- Prove2me | Theorems.hex_ea.hex_b2.Thm_GlobalTheory_LatticeBasisClosedBall_isLatBasis_of_closedBall
-- name    : GlobalTheory.LatticeBasisClosedBall.isLatBasis_of_closedBall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:27:27.05206+00:00
-- url     : https://prove2.me/theorems/eab2a3b6-6cd8-554f-b495-139b68e5bca1
-- title:
--   Lattice Basis Closed Ball: is Lat Basis of closed Ball
-- statement:
--   The Lattice Basis Closed Ball construction uses the is Lat Basis of closed Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLatBasisOfClosedBall.lean#L18-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLatBasisOfClosedBall.lean#L18-L43

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_94.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisOfClosedBall
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.LatticeBasisClosedBall

theorem GlobalTheory.LatticeBasisClosedBall.isLatBasis_of_closedBall : ∀ {g : ℕ} (H : AddSubgroup (Fin g → ℂ)) (lam : Fin (2 * g) → Fin g → ℂ)
    (R : ℝ), LinearIndependent ℝ lam → (∀ j : Fin (2 * g), lam j ∈ H) → ∑ j : Fin (2 * g), ‖lam j‖ ≤ R →
    (∀ w ∈ Metric.closedBall (0 : Fin g → ℂ) R, w ∈ H →
      ∃ m : Fin (2 * g) → ℤ, w = ∑ j : Fin (2 * g), m j • lam j) →
    GlobalTheory.ShFam.Hor.LogCh.IsLatBasis (↑H : Set (Fin g → ℂ)) lam := by sorry
