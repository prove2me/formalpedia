-- Prove2me | Theorems.hex_fa.hex_f9.Thm_GlobalTheory_PhiGam_Window_nab_mem
-- name    : GlobalTheory.PhiGam.Window.nab_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:57:08.714555+00:00
-- url     : https://prove2.me/theorems/faf997e8-5cd3-48bf-80df-0c6dc94845cf
-- title:
--   Window: nab mem
-- statement:
--   The Window construction uses the nab mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NabBijectiveWindow.lean#L132-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NabBijectiveWindow.lean#L132-L135

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]

theorem GlobalTheory.PhiGam.Window.nab_mem {g : V →ₗ[k] V} {N : Submodule k⟦X⟧ V} (hC : CondC g N) {n : V} (hn : n ∈ N) :
    nab g n ∈ N := by sorry
