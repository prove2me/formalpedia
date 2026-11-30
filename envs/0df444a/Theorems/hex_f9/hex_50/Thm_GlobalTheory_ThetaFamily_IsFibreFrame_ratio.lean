-- Prove2me | Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
-- name    : GlobalTheory.ThetaFamily.IsFibreFrame.ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:31:56.611603+00:00
-- url     : https://prove2.me/theorems/f9506d50-b4fc-5222-9fff-a2e9ac9696d3
-- title:
--   Is Fibre Frame: ratio
-- statement:
--   The Is Fibre Frame construction uses the ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L73-L92

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Topology
open Filter
open GlobalTheory GlobalTheory.ThetaFamily
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : RigLB G}
variable {y : Sp ℂ ⟶ S} {e : (Fin g → ℂ) → (Sp ℂ ⟶ G.left)} {θ θ' : (Fin g → ℂ) → ℂ} {fr : L.L.ι → (Fin g → ℂ) → ℂ}

theorem GlobalTheory.ThetaFamily.IsFibreFrame.ratio (h : IsFibreFrame L y e θ fr) (he : ∀ z, e z ≫ G.hom = y) (hθ : θ ≠ 0) {V : S.Opens}
    {θ₀ : ∀ j, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.L.U j)} (hV : SpansFibre L y V θ₀) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ j z, ⊤ ≤ e z ⁻¹ᵁ L.L.U j →
      fr j z * a⁻¹ * θ z = valAt' (e z) (G.hom ⁻¹ᵁ V ⊓ L.L.U j) (θ₀ j) := by sorry
