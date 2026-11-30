-- Prove2me | Theorems.hex_e0.hex_aa.Thm_GlobalTheory_T_lattice_facts_of_normal_holds
-- name    : GlobalTheory.T.lattice_facts_of_normal_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:27:54.307447+00:00
-- url     : https://prove2.me/theorems/e0aae358-3f76-598c-8186-526c2a117220
-- title:
--   T: lattice facts of normal holds
-- statement:
--   The T construction uses the lattice facts of normal holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeFactsOfNormalHoldsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeFactsOfNormalHoldsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8c.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFactsOfNormalHolds
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_22.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFactsOfNormalHoldsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_facts_of_normal_holds : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → p.Prime → IsNoetherianRing R → IsFractionRing R Ω → IsIntegrallyClosedIn R Ω → ∀ φ : Equiv.Perm Sg, D.TestFacts R p w χ φ → D.Good₁ R p χ → D.Good₂ R p χ → D.Facts R p w χ φ := by sorry
