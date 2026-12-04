-- Prove2me | Theorems.hex_ec.hex_7a.Thm_GlobalTheory_UnipKill_toL_tv
-- name    : GlobalTheory.UnipKill.toL_tv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:43:47.909302+00:00
-- url     : https://prove2.me/theorems/ec7a4e3e-d63e-5f87-9241-81524dd31eb3
-- title:
--   Unip Kill: to L tv
-- statement:
--   The Unip Kill construction uses the to L tv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperMatrixUnitKillsUnipotentInvariantOnLevi.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperMatrixUnitKillsUnipotentInvariantOnLevi.lean#L74-L80

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_d4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperMatrixUnitKillsUnipotentInvariantOnLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.UnipKill
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem GlobalTheory.UnipKill.toL_tv {p q : Fin N} (hpq : p ≠ q) (x : Cinf E) (t : ℝ) :
    toL ((tv hpq (t • x) : GL (Fin N) (Cinf E)) : Matrix (Fin N) (Fin N) (Cinf E)) =
      oneL E N + t • toL (Matrix.single p q x) := by sorry
