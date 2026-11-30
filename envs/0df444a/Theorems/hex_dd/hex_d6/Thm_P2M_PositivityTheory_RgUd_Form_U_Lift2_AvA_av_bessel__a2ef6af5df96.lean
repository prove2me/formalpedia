-- Prove2me | Theorems.hex_dd.hex_d6.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_bessel__a2ef6af5df96
-- name    : P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_bessel__a2ef6af5df96
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:17:23.986354+00:00
-- url     : https://prove2.me/theorems/ddd67bab-529b-5410-a238-bc23441551d6
-- title:
--   P2 M Positivity Theory Rg Ud Form U Lift2 Av A av bessel  a2ef6af5df96: P2 M Positivity Theory Rg Ud Form U Lift2 Av A av bessel  a2ef6af5df96
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Lift2 Av A av bessel  a2ef6af5df96 construction uses the P2 M Positivity Theory Rg Ud Form U Lift2 Av A av bessel  a2ef6af5df96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/BesselAbs.lean#L89-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/BesselAbs.lean#L89-L122

import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SummandInv
import Definitions.hex_59.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_BesselAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_bessel__a2ef6af5df96 (φ : AddChar k Circle) (hφ : Continuous φ) (col : (Fin n → k) → V →ₗ[ℂ] V)
    (hc0 : ∀ v, col 0 v = v) (hca : ∀ x y v, col (x + y) v = col x (col y v)) (hsm : ∀ v, IsOpen {x | col x v = v})
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hB : Psd B) (hBc : ∀ x v w, B (col x v) (col x w) = B v w)
    (A : AddSubgroup (Fin n → k)) (hA : Lat A) (s : Finset (Fin n → k))
    (hs : ∀ ξ ∈ s, ∀ ξ' ∈ s, ξ - ξ' ∈ perp φ A → ξ = ξ') (v : V) :
    ∑ ξ ∈ s, (B (av φ col ξ A v) v).re ≤ (B v v).re := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Lift2».«AvA».«av_bessel'» := P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_bessel__a2ef6af5df96
