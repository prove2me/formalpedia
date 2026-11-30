-- Prove2me | Theorems.hex_e6.hex_21.Thm_GroundTheory_Automorphic_Parabolic_exists_finset_span_leviJacquetRep
-- name    : GroundTheory.Automorphic.Parabolic.exists_finset_span_leviJacquetRep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:13.438366+00:00
-- url     : https://prove2.me/theorems/e62117af-e14f-5d60-9060-a31b0b025218
-- title:
--   Parabolic: exists finset span levi Jacquet Rep
-- statement:
--   The Parabolic construction uses the exists finset span levi Jacquet Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviJacquet.lean#L155-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviJacquet.lean#L155-L224

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology MeasureTheory Measure
universe u
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ}
variable {U : Type*} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (levi F n β) U}

theorem GroundTheory.Automorphic.Parabolic.exists_finset_span_leviJacquetRep (h : Refines β γ) (hρ : IsSmooth ρ) {v : U}
    (hv : Submodule.span ℂ (Set.range fun g : levi F n β => ρ g v) = ⊤) :
    ∃ S : Finset (LeviJacquetModule β γ ρ),
      Submodule.span ℂ {x | ∃ m, ∃ s ∈ S, x = leviJacquetRep h ρ m s} = ⊤ := by sorry
