-- Prove2me | Theorems.hex_e3.hex_75.Thm_GlobalTheory_CompanionTheory_CommAlg_linearIndependent_span_of_dual_unit
-- name    : GlobalTheory.CompanionTheory.CommAlg.linearIndependent_span_of_dual_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:17.828452+00:00
-- url     : https://prove2.me/theorems/e3755cad-ddf3-4582-b756-4bab844965e2
-- title:
--   Comm Alg: linear Independent span of dual unit
-- statement:
--   The Comm Alg construction uses the linear Independent span of dual unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualFamilyIsBasis.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualFamilyIsBasis.lean#L8-L39

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_58.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualFamilyIsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg

theorem GlobalTheory.CompanionTheory.CommAlg.linearIndependent_span_of_dual_unit :
    ∀ (V : Type) [CommRing V] (L : Type) [AddCommGroup L] [Module V L] (n : ℕ)
      (b : Module.Basis (Fin n) V L) (u : Fin n → L) (f : Fin n → (L →ₗ[V] V)) (N : V),
      IsUnit N → (∀ i j, f j (u i) = if i = j then N else 0) →
      LinearIndependent V u ∧ Submodule.span V (Set.range u) = ⊤ := by sorry
