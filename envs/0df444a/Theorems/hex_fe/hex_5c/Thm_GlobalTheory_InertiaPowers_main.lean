-- Prove2me | Theorems.hex_fe.hex_5c.Thm_GlobalTheory_InertiaPowers_main
-- name    : GlobalTheory.InertiaPowers.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:42:47.492215+00:00
-- url     : https://prove2.me/theorems/fe5cb61f-cb6d-4150-bb54-27309ff09113
-- title:
--   Inertia Powers: main
-- statement:
--   The Inertia Powers construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexStabilizer.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexStabilizer.lean#L41-L64

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_CycInertial_main
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.InertiaPowers

theorem GlobalTheory.InertiaPowers.main : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 →
    ∀ F : Finset Ω, ∃ D : ℕ, 1 ≤ D ∧ ∀ (n : ℕ) (u : (ZMod (l ^ n))ˣ),
      ∃ s ∈ Ine (F := ℚ) A, (∀ x ∈ F, s x = x) ∧ cycMod ℚ Ω l n s = u ^ D := by sorry
