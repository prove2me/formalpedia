-- Prove2me | Theorems.hex_fe.hex_9f.Thm_GlobalTheory_HodgeLin_frame_ext
-- name    : GlobalTheory.HodgeLin.frame_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:07:00.773747+00:00
-- url     : https://prove2.me/theorems/fe9f1a38-77e6-56ae-8543-fb2f63dd6c54
-- title:
--   Hodge Lin: frame ext
-- statement:
--   The Hodge Lin construction uses the frame ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDeterminantLinearisationEquivariantPullback.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDeterminantLinearisationEquivariantPullback.lean#L45-L50

import Mathlib
import Definitions.hex_be.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrvEqSelf
import Definitions.hex_5a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTransportEquivariantCartesianPreservesComStatement
import Definitions.hex_b1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameTransportCartesianAutomorphismStatement
import Definitions.hex_ef.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorDominantPullbackWithClassStatement
import Definitions.hex_70.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkMapIdentityModMaximalOfFixedPointStatement
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDeterminantLinearisationEquivariantPullback
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
open GlobalTheory.EqvTrans
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeLin
open GlobalTheory.ShFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Zm : Model Xo c β}

theorem GlobalTheory.HodgeLin.frame_ext {R : Type} [CommRing R] {φ : c.F →+* R} {x : Sp R ⟶ Zm.X} {f g : EigFrame Zm φ x}
    (h : ∀ τ i, f.v τ i = g.v τ i) : f = g := by sorry
