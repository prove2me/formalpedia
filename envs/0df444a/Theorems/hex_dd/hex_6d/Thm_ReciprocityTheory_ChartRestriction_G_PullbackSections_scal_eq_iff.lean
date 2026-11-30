-- Prove2me | Theorems.hex_dd.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_scal_eq_iff
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.scal_eq_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:40:11.844184+00:00
-- url     : https://prove2.me/theorems/dd6de991-ac68-5fac-b939-6d84fc6eaed0
-- title:
--   Pullback Sections: scal eq iff
-- statement:
--   The Pullback Sections construction uses the scal eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridge.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridge.lean#L82-L92

import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.scal_eq_iff (s t : LB.Sec (PPx x)) (a : S) :
    (∀ i, s.f i = scal x a i * t.f i) ↔ ∀ i, ∀ y ∈ (PPx x).U i,
      gs (𝟙 _) y _ (s.f i) = cst (fst (Over.mk x) Xo.univ.t.G).left y a * gs (𝟙 _) y _ (t.f i) := by sorry
