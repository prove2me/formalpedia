-- Prove2me | Theorems.hex_fe.hex_42.Thm_GlobalTheory_ShFam_Hor_Mark_exists_match_of_lifts
-- name    : GlobalTheory.ShFam.Hor.Mark.exists_match_of_lifts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:06:29.487369+00:00
-- url     : https://prove2.me/theorems/fe424ddd-69c1-580c-bd4f-009f4ba594aa
-- title:
--   Mark: exists match of lifts
-- statement:
--   The Mark construction uses the exists match of lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConstantPeriodMarkingUniversalCover.lean#L237-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConstantPeriodMarkingUniversalCover.lean#L237-L250

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundaryStatement
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometryStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCover
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory.HolHom Filter
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.Mark
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ} {g : ℕ} {e : Fin g ≃ Letter Dw} {Fu : Fam Xo c σ e} {n g' r k : ℕ}
  {ch : OpenPartialHomeomorph (CxPts (genStr Z) σ) (Fin n → ℂ)} {ex : ExpMaps Z σ g'}
  {lam : (Fin n → ℂ) → Fin r → Fin g' → ℂ} {ρ : Fin g' → Fin r → ℂ}
variable {x : CxPts (genStr Z) σ} {i : Fin Fu.n} {P : (Fu.Di i).La →+ (Fin g → ℂ)} {y : Sp ℂ ⟶ Xo.XF c}

theorem GlobalTheory.ShFam.Hor.Mark.exists_match_of_lifts (h : IsExpChart ch ex) (hx : x ∈ ch.source)
    (hP : IsPeriod (Fu.Di i) (fun j => Formalism.L2.PjFree.relab c σ (e j).1) P) (hu : y ≫ pullback.fst _ _ = Fu.u i P)
    (hy : y ≫ Z.jQ = x.1) {e₁ : (Fin g → ℂ) → (Over.mk y ⟶ Z.oF.t.G)} {e₂ : (Fin g' → ℂ) → (Over.mk y ⟶ Z.oF.t.G)}
    (h₁ : ∀ z, (e₁ z).left ≫ Z.m0.toSABMap.φ = (Fu.ex i P z).left) (h₂ : ∀ z, (e₂ z).left ≫ Z.m.φ = (ex x z).left) :
    IsEx e₂ ∧ ∃ L, Match Fu ex x i P y L ∧ ∀ z, e₁ z = e₂ (L z) := by sorry
