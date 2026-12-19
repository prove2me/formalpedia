-- Prove2me | Theorems.hex_e0.hex_b0.Thm_GlobalTheory_Mem_R3_ResEx_pins_res
-- name    : GlobalTheory.Mem.R3.ResEx.pins_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T07:25:32.328524+00:00
-- url     : https://prove2.me/theorems/e0b0b6f8-e6f3-5788-9f5c-dc7a02390ee7
-- title:
--   Res Ex: pins res
-- statement:
--   The Res Ex construction uses the pins res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IntertwinersExistScalarUpdateInvariant.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IntertwinersExistScalarUpdateInvariant.lean#L112-L119

import Mathlib
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ComplexSidePlacesIffMemNonzeroIndexPlaces
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_e2.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IntertwinersExistScalarUpdateInvariant
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.ResEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {T : Top.TwDat X.B}
  {Wt Wt' : Set X.B.places.Pl}
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.R3.ResEx.pins_res (z : Dat X I hX T Wt) (h : Wt' ⊆ Wt) (hc : ConjStable X Wt') (e : z.R.toRealDat.ExAt) (k l)
    (hs : ((z.resR h).updS k l).IsScal (face0 X I hX (usedOf I T Wt') z.Xg z.tr)) :
    Pins ((z.resR h).updS k l) (face0 X I hX (usedOf I T Wt') z.Xg z.tr) z.cG := by sorry
