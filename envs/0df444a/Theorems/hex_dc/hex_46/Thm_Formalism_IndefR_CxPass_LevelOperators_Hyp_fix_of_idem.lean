-- Prove2me | Theorems.hex_dc.hex_46.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_fix_of_idem
-- name    : Formalism.IndefR.CxPass.LevelOperators.Hyp.fix_of_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:21:27.331155+00:00
-- url     : https://prove2.me/theorems/dc4665bb-019b-5acb-8b1f-c9243b3d35c6
-- title:
--   Hyp: fix of idem
-- statement:
--   The Hyp construction uses the fix of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L271-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L271-L274

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G] {F : Type} [AddCommGroup F] [Module K F]
  {σ : K →+* ℂ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {j : F →ₛₗ[σ] V} {r : Representation K G F} {ρ : G → V →ₗ[ℂ] V} {gE : Representation ℂ G E}
  {Θ : V →ₗ[ℂ] E}
open Formalism.IndefR.CxPass.LevelOperators.Hyp
variable (H : Hyp σ j r ρ gE Θ)
include H

theorem Formalism.IndefR.CxPass.LevelOperators.Hyp.fix_of_idem (e : MonoidAlgebra K G) (he : opF r e ∘ₗ opF r e = opF r e) {u : V}
    (hu : u ∈ LinearMap.range (opV σ ρ e)) : opV σ ρ e u = u := by sorry
