-- Prove2me | Theorems.hex_ef.hex_b1.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locSet_back
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locSet_back
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:34:53.592526+00:00
-- url     : https://prove2.me/theorems/efb191ac-1448-5ebb-a043-cf855eafa3e3
-- title:
--   Loc In A: loc Set back
-- statement:
--   The Loc In A construction uses the loc Set back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L423-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L423-L468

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
include hf hf' hX

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locSet_back {Lam₂ Lam₃ : Submodule M.L.O V} (hL : ∀ x, x ∈ Lam₃ ↔ e.symm x ∈ Lam₂)
    (φ' : H.Wb t₁.f' ≃ₗ[E] H.Wb f₂')
    (hI : H.Ident t₁ ⟨⊥, t₁.f, f₂', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) φ')
    (hz : H.SendsTo φ'.toLinearMap 1 1 (t₁.f' (Fin.last r)) (f₂' (Fin.last r)))
    (hP : ∀ ψ : H.Wb t₁.f' ≃ₗ[E] H.Wb f₃', H.Ident t₁ ⟨⊥, t₁.f, f₃', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) ψ →
      H.SendsTo ψ.toLinearMap 1 1 (t₁.f' (Fin.last r)) (f₃' (Fin.last r)) →
      H.IsGeneric ⟨Lam₃, t₁.f, f₃', t₁.T, t₁.T'⟩ ∧
        H.Respects t₁ ⟨Lam₃, t₁.f, f₃', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) ψ) :
    H.IsGeneric ⟨Lam₂, t₁.f, f₂', t₁.T, t₁.T'⟩ ∧
      H.Respects t₁ ⟨Lam₂, t₁.f, f₂', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) φ' := by sorry
