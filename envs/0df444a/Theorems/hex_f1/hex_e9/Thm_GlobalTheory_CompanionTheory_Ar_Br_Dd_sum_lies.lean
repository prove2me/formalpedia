-- Prove2me | Theorems.hex_f1.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_sum_lies
-- name    : GlobalTheory.CompanionTheory.Ar.Br.Dd.sum_lies
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:19:56.293443+00:00
-- url     : https://prove2.me/theorems/f1e92522-784e-5f72-ba78-54a7f83b5cfe
-- title:
--   Dd: sum lies
-- statement:
--   The Dd construction uses the sum lies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LocalValuationLogNormsExistence.lean#L282-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LocalValuationLogNormsExistence.lean#L282-L295

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
open Classical

theorem GlobalTheory.CompanionTheory.Ar.Br.Dd.sum_lies (la : HeightOneSpectrum (𝓞 K)) (hp : ((p : ℕ) : 𝓞 K) ∈ la.asIdeal) {π : K}
    (hπ : la.valuation K π = WithZero.exp (-1 : ℤ)) :
    ∑ κ : K →+* ℂ_[p], (if placeOf κ = la then Real.log ‖κ π‖ else 0) =
      -Real.log (Ideal.absNorm la.asIdeal : ℝ) := by sorry
