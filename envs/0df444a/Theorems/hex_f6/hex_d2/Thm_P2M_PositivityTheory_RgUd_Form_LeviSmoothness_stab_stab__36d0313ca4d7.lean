-- Prove2me | Theorems.hex_f6.hex_d2.Thm_P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_stab__36d0313ca4d7
-- name    : P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_stab__36d0313ca4d7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T03:57:03.499381+00:00
-- url     : https://prove2.me/theorems/f6d24b7b-6653-51fd-b2cb-4f0b33beafd2
-- title:
--   P2 M Positivity Theory Rg Ud Form Levi Smoothness stab stab  36d0313ca4d7: P2 M Positivity Theory Rg Ud Form Levi Smoothness stab stab  36d0313ca4d7
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Levi Smoothness stab stab  36d0313ca4d7 construction uses the P2 M Positivity Theory Rg Ud Form Levi Smoothness stab stab  36d0313ca4d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/Stabilizers/Stab.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/Stabilizers/Stab.lean#L95-L105

import Definitions.hex_bf.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_ExistsBallPf
import Definitions.hex_0a.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_ConjCircleEqOne
import Definitions.hex_41.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_VmvMulVecApply
import Definitions.hex_d0.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_Stab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.stab
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}

theorem P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_stab__36d0313ca4d7 (hB : Lv ψ h π s B) (K : Subgroup (GL (Fin (m + 1)) k)) (hK : IsOpen (K : Set (GL (Fin (m + 1)) k)))
    {A₀ : AddSubgroup (Fin (m + 1) → k)} (hA₀ : IsLat A₀) :
    ∃ A₁, IsLat A₁ ∧ A₀ ≤ A₁ ∧ ∀ v w, FixK (by omega) π K v → FixK (by omega) π K w → ∀ A, IsLat A → A₁ ≤ A →
      ((A₀.relIndex A : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) A v) w =
        ((A₀.relIndex A₁ : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) A₁ v) w := by sorry

alias «PositivityTheory».«RgUd».«Form».«LeviSmoothness».«stab».«stab'» := P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_stab__36d0313ca4d7
