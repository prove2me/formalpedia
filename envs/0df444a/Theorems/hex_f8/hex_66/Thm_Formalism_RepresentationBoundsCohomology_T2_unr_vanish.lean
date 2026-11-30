-- Prove2me | Theorems.hex_f8.hex_66.Thm_Formalism_RepresentationBoundsCohomology_T2_unr_vanish
-- name    : Formalism.RepresentationBoundsCohomology.T2.unr_vanish
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:44.518228+00:00
-- url     : https://prove2.me/theorems/f866523a-d6c8-5eee-a8a9-639431530162
-- title:
--   T2: unr vanish
-- statement:
--   The T2 construction uses the unr vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CupProductVanishing/CupProductProofs/CoboundaryTrivialActionZero.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CupProductVanishing/CupProductProofs/CoboundaryTrivialActionZero.lean#L28-L34

import Definitions.hex_a1.hex_53.Def_Formalism_WachLatticeTwists_CupProductVanishing_StatVhEInChi
import Definitions.hex_9f.hex_cf.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_CoboundaryTrivialActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open Formalism.RepresentationBoundsCohomology.BR
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.T2
variable {O : Type*} [CommRing O] {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] [Module O M]

theorem Formalism.RepresentationBoundsCohomology.T2.unr_vanish (ρ : Representation O Γ M) (h : ∀ g m, ρ g m = m) (I : Subgroup Γ) (z : coZ1s ρ)
    (hz : (Submodule.mkQ _ z : H1z ρ) ∈ unrH1 ρ I) (g : Γ) (hg : g ∈ I) : (z : Γ → M) g = 0 := by sorry
