-- Prove2me | Theorems.hex_ff.hex_68.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_all_first_form
-- name    : Formalism.RepresentationBoundsCohomology.SF.realization_all_first_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:23.520365+00:00
-- url     : https://prove2.me/theorems/ff681e1a-4104-5a78-a48a-1f160ee6ce13
-- title:
--   SF: realization all first form
-- statement:
--   The SF construction uses the realization all first form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/TopAllF.lean#L17-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/TopAllF.lean#L17-L113

import Definitions.hex_93.hex_b9.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TopWAF
import Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
import Definitions.hex_0c.hex_e5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TopAllF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2 Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
set_option maxHeartbeats 8000000

theorem Formalism.RepresentationBoundsCohomology.SF.realization_all_first_form : StatRealAll1F := by sorry
