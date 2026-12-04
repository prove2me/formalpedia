-- Prove2me | Theorems.hex_e9.hex_37.Thm_GlobalTheory_UnipKill_tv_mem_unipRad
-- name    : GlobalTheory.UnipKill.tv_mem_unipRad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:43:58.695599+00:00
-- url     : https://prove2.me/theorems/e937338f-ef23-5a99-8ef2-3335706ad812
-- title:
--   Unip Kill: tv mem unip Rad
-- statement:
--   The Unip Kill construction uses the tv mem unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperMatrixUnitKillsUnipotentInvariantOnLevi.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperMatrixUnitKillsUnipotentInvariantOnLevi.lean#L46-L66

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_d4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperMatrixUnitKillsUnipotentInvariantOnLevi
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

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
variable {R S : Type} [CommRing R] [CommRing S] {α : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] {N : ℕ}

theorem GlobalTheory.UnipKill.tv_mem_unipRad (e : (Σ a, m a) ≃ Fin N) {p q : Fin N} (hpq : blk e p < blk e q) (c : R) :
    tv (ne_of_blk_lt e hpq) c ∈ unipRad R e := by sorry
