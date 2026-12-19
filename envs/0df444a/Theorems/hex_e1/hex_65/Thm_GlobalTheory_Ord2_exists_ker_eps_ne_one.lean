-- Prove2me | Theorems.hex_e1.hex_65.Thm_GlobalTheory_Ord2_exists_ker_eps_ne_one
-- name    : GlobalTheory.Ord2.exists_ker_eps_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T06:35:53.56248+00:00
-- url     : https://prove2.me/theorems/e165f93d-0eb1-5dfd-94f9-bce774086c63
-- title:
--   Ord2: exists ker eps ne one
-- statement:
--   The Ord2 construction uses the exists ker eps ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKerRepCyclotomicNeOneNormalForm.lean#L138-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKerRepCyclotomicNeOneNormalForm.lean#L138-L157

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_d8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomPadicIntTrivialOfIrreducibleCompactRepStatement
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKerRepCyclotomicNeOneNormalForm
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2
open GlobalTheory.Ord2.ImZ

theorem GlobalTheory.Ord2.exists_ker_eps_ne_one : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ)
    (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∃ z ∈ W.ker, eps l z ≠ 1 := by sorry
