-- Prove2me | Theorems.hex_e7.hex_7d.Thm_GlobalTheory_UnitaryRep_exists_isSimpleOver_of_unitary
-- name    : GlobalTheory.UnitaryRep.exists_isSimpleOver_of_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:59:10.452487+00:00
-- url     : https://prove2.me/theorems/e77d96d3-f0ae-5c69-b08b-235835889c3a
-- title:
--   Unitary Rep: exists is Simple Over of unitary
-- statement:
--   The Unitary Rep construction uses the exists is Simple Over of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormInvariantQuotientDefinite.lean#L140-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormInvariantQuotientDefinite.lean#L140-L240

import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_49.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormOrthogonalDecompositionStatement
import Definitions.hex_b4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitOrthogonalComplementStatement
import Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianInvariantFormOrthogonalSplitStatement
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormInvariantQuotientDefinite
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory GlobalTheory.UnitaryRep

theorem GlobalTheory.UnitaryRep.exists_isSimpleOver_of_unitary : ∀ {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] (ρ : G →* Module.End ℂ V)
    (𝒦 : Set (Subgroup G)) (B : V → V → ℂ) (D N : Submodule ℂ V)
    (hD : ∀ g, ∀ x ∈ D, ρ g x ∈ D) (hND : N ≤ D) (hne : N ≠ D) (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, B (x + y) z = B x z + B y z)
    (hsmul : ∀ c : ℂ, ∀ x ∈ D, ∀ y ∈ D, B (c • x) y = c * B x y)
    (hherm : ∀ x ∈ D, ∀ y ∈ D, B y x = starRingEnd ℂ (B x y))
    (hpos : ∀ x ∈ D, 0 ≤ (B x x).re)
    (hinv : ∀ g, ∀ x ∈ D, ∀ y ∈ D, B (ρ g x) (ρ g y) = B x y)
    (hrad : ∀ x ∈ D, B x x = 0 → x ∈ N)
    (hsm : ∀ x ∈ D, ∃ K ∈ 𝒦, ∀ k ∈ K, ρ k x = x)
    (hfin : ∀ K ∈ 𝒦, ∀ x ∈ D, {y | ∃ k ∈ K, ρ k x = y}.Finite)
    (hadm : ∀ K ∈ 𝒦, ∀ x ∈ D, ∃ s : Finset V, (↑s ⊆ (D : Set V)) ∧
      ∀ y ∈ Submodule.span ℂ (Set.range fun g => ρ g x), (∀ k ∈ K, ρ k y = y) →
        ∃ z ∈ Submodule.span ℂ (s : Set V), B (y - z) (y - z) = 0),
    ∃ S : Submodule ℂ V, S ≤ D ∧ GlobalTheory.ThKLocSS.IsSimpleOver (Set.range ρ) N S := by sorry
