-- Prove2me | Theorems.hex_df.hex_c5.Thm_Formalism_IndefR_flipTwoThree_scalar_rat
-- name    : Formalism.IndefR.flipTwoThree.scalar_rat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:11:03.129814+00:00
-- url     : https://prove2.me/theorems/dfc5345e-65a8-5228-bc05-fc854b6ce499
-- title:
--   flip Two Three: scalar rat
-- statement:
--   The flip Two Three construction uses the scalar rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L82-L90

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (χ χ' : (AE D)ˣ →* Circle)
    (ω ω' : GA D V × GA D W →* Module.End ℂ (Hth ψ V W))

theorem Formalism.IndefR.flipTwoThree.scalar_rat (hΘ : ThetaNZ ψ V W) (hω : IsWeilDatum ψ V W χ χ' ω)
    (hω' : IsWeilDatum ψ V W χ χ' ω') (γ : GA D V) (hγ : γ ∈ GQ V) (γ' : GA D W) (hγ' : γ' ∈ GQ W) (c : ℂ)
    (h : ω' (γ, γ') = c • ω (γ, γ')) : c = 1 := by sorry
