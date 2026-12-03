-- Prove2me | Theorems.hex_db.hex_fb.Thm_Formalism_MainNotions_N_K_H0_length_ker_le
-- name    : Formalism.MainNotions.N.K.H0.length_ker_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:48:59.059145+00:00
-- url     : https://prove2.me/theorems/dbfb11fc-ccb1-5d88-a725-d1f6c1aa6196
-- title:
--   H0: length ker le
-- statement:
--   The H0 construction uses the length ker le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/KernelLengthHigherColumns.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/KernelLengthHigherColumns.lean#L76-L84

import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_0f.hex_1d.Def_Formalism_AdmissibleDesigns_KernelLengthHigherColumns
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.H0
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.NG Formalism.BasicNotions Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)

theorem Formalism.MainNotions.N.K.H0.length_ker_le {O G M M' : Type} [CommRing O] [Group G] [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
    (S : Submodule O M) (ρ' : Representation O G M') (f : M →ₗ[O] M') (hf : Function.Injective f)
    (h : ∀ m ∈ S, ∀ g, ρ' g (f m) = f m) :
    Module.length O ↥S ≤ Module.length O ↥(Representation.invariants ρ') := by sorry
