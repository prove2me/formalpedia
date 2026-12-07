-- Prove2me | Theorems.hex_e1.hex_f0.Thm_GlobalTheory_BigTop_Fun_FieldProbe_degree_of_fit
-- name    : GlobalTheory.BigTop.Fun.FieldProbe.degree_of_fit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:40.530118+00:00
-- url     : https://prove2.me/theorems/e1f096fb-3bd1-57ae-ad52-dc61da0333d4
-- title:
--   Field Probe: degree of fit
-- statement:
--   The Field Probe construction uses the degree of fit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotLeafMMZero.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotLeafMMZero.lean#L131-L137

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_cd.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotLeafMMZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.FieldProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem GlobalTheory.BigTop.Fun.FieldProbe.degree_of_fit (p : PtAt ex Csz) (CF : ℝ) (G : Grid p CF) (h : GridFit p G)
    (h0 : Ideal.absNorm G.pl.v0.asIdeal = GlobalTheory.ChiGrid.q0 D) :
    GlobalTheory.ChiGrid.q0 D ^ ⌊GlobalTheory.ChiGrid.sizeP D CF p.Z.b / Real.log (GlobalTheory.ChiGrid.q0 D)⌋₊ ≤ Module.finrank ℚ D.LL0 := by sorry
