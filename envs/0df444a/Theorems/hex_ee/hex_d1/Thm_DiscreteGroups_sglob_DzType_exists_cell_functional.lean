-- Prove2me | Theorems.hex_ee.hex_d1.Thm_DiscreteGroups_sglob_DzType_exists_cell_functional
-- name    : DiscreteGroups.sglob.DzType.exists_cell_functional
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:08:23.429475+00:00
-- url     : https://prove2.me/theorems/eed1f128-70d9-54e5-a3c7-5876b242bf0b
-- title:
--   Dz Type: exists cell functional
-- statement:
--   The Dz Type construction uses the exists cell functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsCellFunctional.lean#L12-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsCellFunctional.lean#L12-L78

import Mathlib
import Definitions.hex_c0.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenFun
import Definitions.hex_31.hex_8b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsCellFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.exists_cell_functional {S : Subgroup (GL (Fin m) k)} (hS1 : KOne k (Fin m) ≤ S)
    (hS2 : S ≤ KO k (Fin m))
    (hS3 : ∀ y ∈ S, ∀ a b, a < b → valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a b) < 1)
    (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
    (ψ : AddChar k Circle) (hψc : Continuous ψ) (hψ : ∀ x, valuation k x < 1 → ψ x = 1) :
    ∃ l : Module.Dual ℂ (PS k m), IsFunctional ψ⁻¹ (psOne k m) l ∧ l (cellVec hS1 hS4) ≠ 0 := by sorry
