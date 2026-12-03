-- Prove2me | Theorems.hex_ea.hex_4d.Thm_Formalism_MainNotions_N_K_length_le_of_injTie
-- name    : Formalism.MainNotions.N.K.length_le_of_injTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:38:07.226178+00:00
-- url     : https://prove2.me/theorems/ea4df782-65ca-5c2f-9401-c6962827eaf9
-- title:
--   K: length le of inj Tie
-- statement:
--   The K construction uses the length le of inj Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L176-L180

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Finset
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A T' G : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group G] [TopologicalSpace G]

theorem Formalism.MainNotions.N.K.length_le_of_injTie {H H' : Type} [AddCommGroup H] [Module O H] [AddCommGroup H'] [Module O H']
    {S : Submodule O H} {S' : Submodule O H'} (h : InjTie S S') :
    Module.length O ↥S ≤ Module.length O ↥S' := by sorry
