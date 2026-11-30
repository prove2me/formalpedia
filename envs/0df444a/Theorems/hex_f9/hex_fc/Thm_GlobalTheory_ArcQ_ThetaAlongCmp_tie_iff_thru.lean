-- Prove2me | Theorems.hex_f9.hex_fc.Thm_GlobalTheory_ArcQ_ThetaAlongCmp_tie_iff_thru
-- name    : GlobalTheory.ArcQ.ThetaAlongCmp.tie_iff_thru
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:24:03.65403+00:00
-- url     : https://prove2.me/theorems/f9fc1353-b9ce-564e-9825-f85024a74367
-- title:
--   Theta Along Cmp: tie iff thru
-- statement:
--   The Theta Along Cmp construction uses the tie iff thru property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessThetaPullback.lean#L140-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessThetaPullback.lean#L140-L176

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.ThetaAlongCmp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B B₁ B₂ : Scheme.{0}} {t : SAB H B}
  {t₁ : SAB H B₁} {T : SAB H B₂} {f : Sp V ⟶ B} {p : B₁ ⟶ Xo.X} {q : B₁ ⟶ B₂} {χ : B ⟶ B₂} {u : Sp V ⟶ B₁}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (n0 : SABMap t₁ Xo.univ.t p) (n1 : SABMap t₁ T q)
  (n2 : SABMap t T χ) (m : SABMap G t₁ u)

theorem GlobalTheory.ArcQ.ThetaAlongCmp.tie_iff_thru (hG : Out.GlobalFnsSt) (hx : x = u ≫ p) (hu : u ≫ q = f ≫ χ) (e₁ : m1.φ = m.φ ≫ n0.φ)
    (e₂ : m.φ ≫ n1.φ = m2.φ ≫ n2.φ)
    {w₀ : LB.Iso t₁.PP.L (Xo.univ.t.PP.L.pull n0.φ)} {w₁ : LB.Iso t₁.PP.L (T.PP.L.pull n1.φ)}
    {w₂ : LB.Iso t.PP.L (T.PP.L.pull n2.φ)} (r₀ : RigIso n0 w₀) (r₁ : RigIso n1 w₁) (r₂ : RigIso n2 w₂)
    (θ : LB.Sec t.PP.L) (s : LB.Sec (PPx x)) : Comparison₂ m1 m2 θ s ↔ Thru m1 m2 n0 n1 n2 m w₀ w₁ w₂ θ s := by sorry
