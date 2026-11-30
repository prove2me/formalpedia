-- Prove2me | Theorems.hex_dc.hex_d2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_snd__d8396e0cb0f8
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_snd__d8396e0cb0f8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:58.531219+00:00
-- url     : https://prove2.me/theorems/dcd29e41-d57c-57dd-a402-101f131c1f50
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections bc V snd  d8396e0cb0f8: P2 M Reciprocity Theory Chart Restriction G Pullback Sections bc V snd  d8396e0cb0f8
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections bc V snd  d8396e0cb0f8 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections bc V snd  d8396e0cb0f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridge.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridge.lean#L124-L129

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
variable {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X)

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_snd__d8396e0cb0f8 : bcV ψ x ≫ pullback.fst _ _ ≫ pullback.fst Xo.univ.t.G.hom x =
    (snd (Over.mk (spMap ψ ≫ x)) Xo.univ.t.G).left := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«bcV_snd'» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcV_snd__d8396e0cb0f8
