-- Prove2me | Theorems.hex_f7.hex_47.Thm_Formalism_IndefR_Links_onb_exists
-- name    : Formalism.IndefR.Links.onb_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:29:01.69893+00:00
-- url     : https://prove2.me/theorems/f747474e-92be-51d3-8496-0f995a25f464
-- title:
--   Links: onb exists
-- statement:
--   The Links construction uses the onb exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L117-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L117-L141

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.PeterssonHilbertSpace Formalism.IndefR.Eqv

theorem Formalism.IndefR.Links.onb_exists (V : HSp D) (hs : V.SigOK) (hp : V.IsPosDef) (τ : D.what₂.Tau) :
    ∃ B, IsONBasis (gramAt D V τ) 1 B V.rank := by sorry
