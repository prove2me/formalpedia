-- Prove2me | Theorems.hex_fc.hex_f3.Thm_GlobalTheory_BSP_LiftProj_exists_idem_lift
-- name    : GlobalTheory.BSP.LiftProj.exists_idem_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:57:00.541213+00:00
-- url     : https://prove2.me/theorems/fcf37f25-4235-5d42-801b-d4c5254487e7
-- title:
--   Lift Proj: exists idem lift
-- statement:
--   The Lift Proj construction uses the exists idem lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteProjectiveLiftOfIsAdicComplete.lean#L90-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteProjectiveLiftOfIsAdicComplete.lean#L90-L104

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_76.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProjectiveLiftOfIsAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Prism
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LiftProj
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.BSP.LiftProj.exists_idem_lift (𝔞 : Ideal A) [IsAdicComplete 𝔞 A] (y : Matrix n n (A ⧸ 𝔞))
    (hy : y * y = y) :
    ∃ e : Matrix n n A, e * e = e ∧ e.map (Ideal.Quotient.mk 𝔞) = y := by sorry
