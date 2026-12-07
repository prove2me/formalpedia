-- Prove2me | Theorems.hex_f9.hex_e0.Thm_GlobalTheory_CompanionTheory_MajIwa_eq_uni_mul_dg
-- name    : GlobalTheory.CompanionTheory.MajIwa.eq_uni_mul_dg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:42.313243+00:00
-- url     : https://prove2.me/theorems/f9e07662-2b0f-5746-9c54-c50b6eae9a47
-- title:
--   Maj Iwa: eq uni mul dg
-- statement:
--   The Maj Iwa construction uses the eq uni mul dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNormDiagonalReduction.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNormDiagonalReduction.lean#L12-L26

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_8e.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajIwa

theorem GlobalTheory.CompanionTheory.MajIwa.eq_uni_mul_dg (β : G3) (hβ : β ∈ (Reduction.adelicBorel : Subgroup G3))
    (t1 t2 t3 : (𝔸[ℚ])ˣ) (h1 : (β : Matrix (Fin 3) (Fin 3) 𝔸[ℚ]) 0 0 = t1)
    (h2 : (β : Matrix (Fin 3) (Fin 3) 𝔸[ℚ]) 1 1 = t2)
    (h3 : (β : Matrix (Fin 3) (Fin 3) 𝔸[ℚ]) 2 2 = t3) :
    β = uni ((β : Matrix (Fin 3) (Fin 3) 𝔸[ℚ]) 0 1 * ((t2⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]))
          ((β : Matrix (Fin 3) (Fin 3) 𝔸[ℚ]) 0 2 * ((t3⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]))
          ((β : Matrix (Fin 3) (Fin 3) 𝔸[ℚ]) 1 2 * ((t3⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ])) * dg t1 t2 t3 := by sorry
