-- Prove2me | Theorems.hex_e6.hex_c9.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_first_fibre_homeomorph_smul
-- name    : PositivityTheory.RgUd.TP.Desc.Piece.TrI.first_fibre_homeomorph_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:28:28.232196+00:00
-- url     : https://prove2.me/theorems/e6c90904-a9a6-51ca-9054-08c078884fd0
-- title:
--   Tr I: first fibre homeomorph smul
-- statement:
--   The Tr I construction uses the first fibre homeomorph smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/OneFormsMapOfFunctorMorphismSmul.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/OneFormsMapOfFunctorMorphismSmul.lean#L204-L206

import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Definitions.hex_4b.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OneFormsMapOfFunctorMorphismSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.PfBern.Frob
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
  {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q) (τ : Fin D.m → ℕ)
variable {D τ}
variable (D τ)
variable {D τ}

theorem PositivityTheory.RgUd.TP.Desc.Piece.TrI.first_fibre_homeomorph_smul {e₁ : GL (Fin N) k ⧸ GzS Z ≃ₜ Orb D.z} (he₁ : ∀ g : GL (Fin N) k, ((e₁ g : Orb D.z) : Fin D.a0 → _) =
    fun i => cj g (D.z i)) (hZ : CR Z) (h : GzS Z) (y : Fib (p1 D τ e₁)) :
    (hY1 e₁ he₁ hZ (fibSmul (oneFormsMapOfFunctorMorphism_smul he₁) h y)).1 = act h.1 (hY1 e₁ he₁ hZ y).1 := by sorry
