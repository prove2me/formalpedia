-- Prove2me | Theorems.hex_e1.hex_46.Thm_GlobalTheory_UnramGen_exists_normalised
-- name    : GlobalTheory.UnramGen.exists_normalised
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:52:03.882316+00:00
-- url     : https://prove2.me/theorems/e1468488-0a26-5b0d-b31c-1d52587e4faa
-- title:
--   Unram Gen: exists normalised
-- statement:
--   The Unram Gen construction uses the exists normalised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusGenDegreeHomToZl.lean#L14-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusGenDegreeHomToZl.lean#L14-L90

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_f3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDegree
import Definitions.hex_1c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusAndExponentModEq
import Definitions.hex_bf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsForallEqPowOfPowEqSelf
import Definitions.hex_34.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFix
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory GlobalTheory.UnramGen

theorem GlobalTheory.UnramGen.exists_normalised {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (I : Subgroup G) (F : G)
    (hF : (Subgroup.zpowers F ⊔ I).topologicalClosure = ⊤) (z : G → ℤ_[l]) (hc : Continuous z)
    (hadd : ∀ σ τ, z (σ * τ) = z σ + z τ) (hI : ∀ σ ∈ I, z σ = 0) (h0 : ∃ σ, z σ ≠ 0) :
    ∃ ν : G →* Multiplicative ℤ_[l], Continuous ν ∧ (∀ σ ∈ I, ν σ = 1) ∧
      ν F = Multiplicative.ofAdd 1 := by sorry
