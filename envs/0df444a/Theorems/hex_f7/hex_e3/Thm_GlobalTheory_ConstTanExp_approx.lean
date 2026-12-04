-- Prove2me | Theorems.hex_f7.hex_e3.Thm_GlobalTheory_ConstTanExp_approx
-- name    : GlobalTheory.ConstTanExp.approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:26.580268+00:00
-- url     : https://prove2.me/theorems/f7e337c0-6ad2-562b-a5bf-f3d932ff1df0
-- title:
--   Const Tan Exp: approx
-- statement:
--   The Const Tan Exp construction uses the approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentValueEqJetConstantExpansion.lean#L16-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentValueEqJetConstantExpansion.lean#L16-L48

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_e3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToUnitCompLeft
import Definitions.hex_62.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentValueEqJetConstantExpansion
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory.ConstTan
open GlobalTheory GlobalTheory.ConstTanExp

theorem GlobalTheory.ConstTanExp.approx {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : Out.DegData R I}
    {A : Out.PolAV (Spec (CommRingCat.of (FractionRing R)))}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : Out.UnifPre I D A G)
    {e j : ℕ} {σ : Out.H0 U.LG.L j} {f : ∀ α : D.toPre.X, D.toPre.SecB j α} (h : U.ExpandsAt e j σ f)
    {K : Type} (q : K ≃ D.toPre.X) : ∃ F : Finset K, ∀ (S : Type) [CommRing S] [IsLocalRing S] (J : Ideal S)
      [IsAdicComplete J S] (s : Sp S ⟶ Sp R) (g : Out.GtPt D.toPre (Over.mk s)) (x : Sp S ⟶ G.left),
      FormalValue.IsFormalPt U J g x → ∀ (jL : U.LG.L.ι) (jM : D.toPre.P.L.ι), ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL →
      ⊤ ≤ FormalValue.basePt g ⁻¹ᵁ D.toPre.P.L.U jM → ∀ (ω τ φ p : S) (B : K → S), IsUnit ω → IsUnit τ →
      ω * τ = (FormalValue.tau U J x jL jM).val * φ →
      (∀ α jf jt, FormalValue.CohCharts g (q α) jM jf jt →
        ω ^ j * (FormalValue.famVal g (f (q α)) jf * FormalValue.coordVal g (q α) jt) = B α * φ ^ j) →
      FormalValue.secVal U σ x jL = p * τ ^ j → p - ∑ α ∈ F, B α ∈ J ^ (e + 1) := by sorry
