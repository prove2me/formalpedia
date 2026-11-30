-- Prove2me | Theorems.hex_f3.hex_3a.Thm_Formalism_L2_Pj_Par_F_eq
-- name    : Formalism.L2.Pj.Par.F_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:24.974938+00:00
-- url     : https://prove2.me/theorems/f33ad5c1-00b2-5bf5-a51a-18bddfdf18a4
-- title:
--   Par: F eq
-- statement:
--   The Par construction uses the F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L68-L69

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.L2.Pj.Par

theorem Formalism.L2.Pj.Par.F_eq {Q Q' : Par D} (h : Q.PinField) (h' : Q'.PinField) : Q.c.F = Q'.c.F := by sorry
