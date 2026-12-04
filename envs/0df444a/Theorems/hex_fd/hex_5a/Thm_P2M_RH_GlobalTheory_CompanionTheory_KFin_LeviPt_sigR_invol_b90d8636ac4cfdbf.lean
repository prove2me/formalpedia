-- Prove2me | Theorems.hex_fd.hex_5a.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_invol_b90d8636ac4cfdbf
-- name    : P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_invol_b90d8636ac4cfdbf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:57:42.131348+00:00
-- url     : https://prove2.me/theorems/fd5ab912-405a-551f-8754-34e0484f16d0
-- title:
--   P2 M RH Global Theory Companion Theory KFin Levi Pt sig R invol b90d8636ac4cfdbf: P2 M RH Global Theory Companion Theory KFin Levi Pt sig R invol b90d8636ac4cfdbf
-- statement:
--   The P2 M RH Global Theory Companion Theory KFin Levi Pt sig R invol b90d8636ac4cfdbf construction uses the P2 M RH Global Theory Companion Theory KFin Levi Pt sig R invol b90d8636ac4cfdbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L240-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L240-L245

import Mathlib
import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_49.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLevi
import Definitions.hex_e0.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet CompanionTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.LeviPt

theorem P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_invol_b90d8636ac4cfdbf {F E : Type} [Field F] [Field E] [Algebra F E] (A : Type) [CommRing A] [Algebra F A]
    {σ : E →ₐ[F] E} (h : ∀ x, σ (σ x) = x) (x : A ⊗[F] E) : sigR A σ (sigR A σ x) = x := by sorry

alias «GlobalTheory».«CompanionTheory».«KFin».«LeviPt».«sigR_invol» := P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_invol_b90d8636ac4cfdbf
