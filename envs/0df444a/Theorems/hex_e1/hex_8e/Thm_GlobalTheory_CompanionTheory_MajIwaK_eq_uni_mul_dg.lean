-- Prove2me | Theorems.hex_e1.hex_8e.Thm_GlobalTheory_CompanionTheory_MajIwaK_eq_uni_mul_dg
-- name    : GlobalTheory.CompanionTheory.MajIwaK.eq_uni_mul_dg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:11.592173+00:00
-- url     : https://prove2.me/theorems/e18e5ccd-ab72-57fa-b7b5-289c6e98b257
-- title:
--   Maj Iwa K: eq uni mul dg
-- statement:
--   The Maj Iwa K construction uses the eq uni mul dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWBorelMul.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWBorelMul.lean#L14-L28

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWBorelMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajIwaK
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.MajIwaK.eq_uni_mul_dg (β : Ad3.K.G3K K) (hβ : β ∈ (Reduction.adelicBorel : Subgroup (Ad3.K.G3K K)))
    (t1 t2 t3 : (𝔸[K])ˣ) (h1 : (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 0 0 = t1)
    (h2 : (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 1 1 = t2)
    (h3 : (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 2 2 = t3) :
    β = uni ((β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 0 1 * ((t2⁻¹ : (𝔸[K])ˣ) : 𝔸[K]))
          ((β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 0 2 * ((t3⁻¹ : (𝔸[K])ˣ) : 𝔸[K]))
          ((β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 1 2 * ((t3⁻¹ : (𝔸[K])ˣ) : 𝔸[K])) * dg t1 t2 t3 := by sorry
