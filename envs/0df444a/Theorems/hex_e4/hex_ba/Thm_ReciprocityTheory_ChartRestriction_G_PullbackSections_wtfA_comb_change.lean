-- Prove2me | Theorems.hex_e4.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_comb_change
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_comb_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:35.210716+00:00
-- url     : https://prove2.me/theorems/e4ba47fb-df6a-5b47-959f-3bc9353a489a
-- title:
--   Pullback Sections: wtf A comb change
-- statement:
--   The Pullback Sections construction uses the wtf A comb change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPfA.lean#L187-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPfA.lean#L187-L197

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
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
variable {Xo : Moduli Dw l}
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_comb_change (hA : TanAddSt Xo) {m : ℕ} (V : Fin m → (tEps x ⟶ Xo.univ.t.G))
    (hV : ∀ j, IsTanAt x (V j).left) (M : Matrix (Fin m) (Fin m) S) (a : Fin m → S) :
    wtfA_comb x (fun i => wtfA_comb x V (M i)) a = wtfA_comb x V (Matrix.vecMul a M) := by sorry
