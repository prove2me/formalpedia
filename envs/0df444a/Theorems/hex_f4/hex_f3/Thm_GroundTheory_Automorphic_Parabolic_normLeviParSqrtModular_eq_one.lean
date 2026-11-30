-- Prove2me | Theorems.hex_f4.hex_f3.Thm_GroundTheory_Automorphic_Parabolic_normLeviParSqrtModular_eq_one
-- name    : GroundTheory.Automorphic.Parabolic.normLeviParSqrtModular_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:23:51.063039+00:00
-- url     : https://prove2.me/theorems/f4f361f5-e848-4ee9-9362-c24e69bd38ed
-- title:
--   Parabolic: norm Levi Par Sqrt Modular eq one
-- statement:
--   The Parabolic construction uses the norm Levi Par Sqrt Modular eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L292-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L292-L296

import Mathlib
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_99.hex_eb.Def_GroundTheory_AutomorphicForms_GeometricLemmaNormal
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
open Matrix Iwasawa GLnLocal ValuativeRel
open scoped NNReal
open MeasureTheory Measure Measures
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.normLeviParSqrtModular_eq_one {γ δ : Fin n → ℕ} {l : leviPar F n γ δ}
    (hl : (l : GL (Fin n) F) ∈ integralGL F n) : normLeviParSqrtModular F γ δ l = 1 := by sorry
