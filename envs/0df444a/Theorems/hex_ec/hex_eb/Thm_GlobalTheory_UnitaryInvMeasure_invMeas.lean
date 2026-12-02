-- Prove2me | Theorems.hex_ec.hex_eb.Thm_GlobalTheory_UnitaryInvMeasure_invMeas
-- name    : GlobalTheory.UnitaryInvMeasure.invMeas
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:00:47.235961+00:00
-- url     : https://prove2.me/theorems/eceba0b1-1e5c-5ca4-9926-03af9512f8e6
-- title:
--   Unitary Inv Measure: inv Meas
-- statement:
--   The Unitary Inv Measure construction uses the inv Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ContinuousOnRmul.lean#L299-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ContinuousOnRmul.lean#L299-L494

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnRmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UnitaryInvMeasure
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r)
open NumberField MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r)

theorem GlobalTheory.UnitaryInvMeasure.invMeas :
    (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.MeasInvStatement (E := E)) →
    (∀ (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r), ∃ β : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r,
      ContinuousOn β X.dom ∧ ∀ x ∈ X.dom, β x ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r ∧ _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (β x))) →
    (∀ (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (x b : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r), _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x → b ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r →
      (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b) ↔ ∀ τ a, ‖b τ a a‖ = 1 ∧ ∀ c, c ≠ a → b τ a c = 0)) →
    (∀ (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (x0 : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r), _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x0 →
      ∀ C : Set (_root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r), IsCompact C → C ⊆ X.dom → _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.muF X x0 (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.sat X x0 C) < ⊤) →
    (∀ (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (H : Subgroup (X.Ψ → GL (Fin r) ℂ)),
      (∀ g, g ∈ H ↔ X.IsUnitaryC fun τ => (g τ : Matrix (Fin r) (Fin r) ℂ)) →
      LocallyCompactSpace H ∧ SecondCountableTopology H ∧ ∀ x0, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x0 →
        (∀ g : H, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X
          (X.lmulC (fun τ => ((g : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x0)) ∧
        ∃ ι : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → H, ContinuousOn ι {x | _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x} ∧
          (∀ x, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x →
            X.lmulC (fun τ => ((ι x : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x0 = x) ∧
          ∀ g : H, ι (X.lmulC
            (fun τ => ((g : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x0) = g) →
    (∀ (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (H : Subgroup (X.Ψ → GL (Fin r) ℂ)),
      (∀ g, g ∈ H ↔ X.IsUnitaryC fun τ => (g τ : Matrix (Fin r) (Fin r) ℂ)) →
      ∀ [MeasurableSpace H] [BorelSpace H] (x0 : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r), _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x0 →
        ∃ ν : Measure H, ν.IsMulLeftInvariant ∧ IsFiniteMeasureOnCompacts ν ∧
          ∀ φ : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℝ≥0∞, Measurable φ →
            (∀ x ∈ X.dom, ∀ b ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r, φ (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b) = φ x) →
            ∫⁻ g, φ (X.lmulC
              (fun τ => ((g : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x0) ∂ν =
            ∫⁻ z, φ (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x0 z) ∂_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.muF X x0) := by sorry
