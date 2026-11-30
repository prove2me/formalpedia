-- Prove2me | Theorems.hex_ef.hex_62.Thm_GlobalTheory_GermSectionCompare_isFrameLVia_iff
-- name    : GlobalTheory.GermSectionCompare.isFrameLVia_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:54:18.620349+00:00
-- url     : https://prove2.me/theorems/ef62d2a7-1cf4-4fdb-95f7-d858ded850a1
-- title:
--   Germ Section Compare: is Frame LVia iff
-- statement:
--   The Germ Section Compare construction uses the is Frame LVia iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsGermGIffExistsFrame.lean#L297-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsGermGIffExistsFrame.lean#L297-L302

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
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
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X₀ : Scheme.{0}} (t : SAB H X₀)
variable {S : Type} [CommRing S] (x : Sp S ⟶ X₀) {d : ℕ}
variable {t x}
variable {j : JetPts t.G x d} (act : 𝓞 E → Germ.Pt S 1 d) (e : FrameFam t.G x t.PP.L j) (w : PrimIso t)

theorem GlobalTheory.GermSectionCompare.isFrameLVia_iff (eL : FrameL t.G x t.PP.L j) :
    IsFrameLVia w e (act H.w0) eL ↔ GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws.IsFrame e ∧ EndIs t.G x j (t.act.act H.w0) (act H.w0) ∧
      ∀ m, (eL m).IsGen ∧ LB.Gen.Corr t.PP.L _ _ _ _ (eL m)
        (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m) := by sorry
