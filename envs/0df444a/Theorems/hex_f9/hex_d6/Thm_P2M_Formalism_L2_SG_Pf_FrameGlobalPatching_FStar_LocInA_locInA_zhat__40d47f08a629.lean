-- Prove2me | Theorems.hex_f9.hex_d6.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_zhat__40d47f08a629
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_zhat__40d47f08a629
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:30.214647+00:00
-- url     : https://prove2.me/theorems/f9d6b8cb-04c4-5aec-a1ef-a0190eef4eec
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Loc In A loc In A zhat  40d47f08a629: P2 M Formalism L2 SG Pf Frame Global Patching FStar Loc In A loc In A zhat  40d47f08a629
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Loc In A loc In A zhat  40d47f08a629 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Loc In A loc In A zhat  40d47f08a629 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L345-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L345-L349

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.MainNotions.S Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
variable (e : V ≃ₗ[E] V) (hiso : ∀ v w, H.h (e v) (e w) = H.h v w)
variable {r : ℕ} (t₁ : Loc.Term V M r) {f₂' f₃' : Fin (r + 1) → V} (hf : ∀ a, e (t₁.f a) = t₁.f a)
  (hf' : ∀ b, e (f₂' b) = f₃' b) (hX : ∀ v ∈ H.perp (H.X t₁.f), e v - v ∈ H.X t₁.f)
include hiso
include hf hf'

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_zhat__40d47f08a629 : H.Zhat t₁.f f₃' = H.Zhat t₁.f f₂' := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«LocInA».«locInA_zhat'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_zhat__40d47f08a629
