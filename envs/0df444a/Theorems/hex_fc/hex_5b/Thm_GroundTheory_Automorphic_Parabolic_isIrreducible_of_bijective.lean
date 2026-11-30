-- Prove2me | Theorems.hex_fc.hex_5b.Thm_GroundTheory_Automorphic_Parabolic_isIrreducible_of_bijective
-- name    : GroundTheory.Automorphic.Parabolic.isIrreducible_of_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:04.239449+00:00
-- url     : https://prove2.me/theorems/fc5ba2c1-40e0-5351-bf72-1ce99e1a4e04
-- title:
--   Parabolic: is Irreducible of bijective
-- statement:
--   The Parabolic construction uses the is Irreducible of bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L258-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L258-L266

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
open MeasureTheory Measure
variable {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.isIrreducible_of_bijective {G : Type*} [Group G] {V U : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G V}
    {ρ' : Representation ℂ G U} (e : Representation.IntertwiningMap ρ ρ')
    (he : Function.Bijective e) [ρ'.IsIrreducible] : ρ.IsIrreducible := by sorry
