-- Prove2me | Theorems.hex_e8.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_finrank_le_add
-- name    : GlobalTheory.CompanionTheory.Ar.HT.Lagr.finrank_le_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:54.216599+00:00
-- url     : https://prove2.me/theorems/e8c8f8dd-03d9-5876-8f25-79124e248d04
-- title:
--   Lagr: finrank le add
-- statement:
--   The Lagr construction uses the finrank le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L41-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L41-L75

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {O : Type} [CommRing O] [IsDomain O]
variable {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]

theorem GlobalTheory.CompanionTheory.Ar.HT.Lagr.finrank_le_add (B : M →ₗ[O] M →ₗ[O] O) (W N : Submodule O M)
    (hN : ∀ x, x ∈ N ↔ ∀ y ∈ W, B x y = 0) :
    Module.finrank O M ≤ Module.finrank O W + Module.finrank O N := by sorry
