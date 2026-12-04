-- Prove2me | Theorems.hex_ef.hex_4a.Thm_RootFieldNumerics_RF_Num_exists_primes
-- name    : RootFieldNumerics.RF.Num.exists_primes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:36.474958+00:00
-- url     : https://prove2.me/theorems/ef4ae5bc-8e70-52a8-be8d-ec83ad1b4838
-- title:
--   Num: exists primes
-- statement:
--   The Num construction uses the exists primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/LogIdealNonpos.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/LogIdealNonpos.lean#L74-L79

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_0d.hex_13.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NearRecordOfValue
import Definitions.hex_b6.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_NormEqOneOfValuationEqOne
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_3f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_DifferentIdealLogSumRootDiscriminantStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_a5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumEmbeddingsBaseChangeStatement
import Definitions.hex_dd.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SqrtDiscriminantBoundsCmFieldStatement
import Definitions.hex_dd.hex_f1.Def_Development_WeilBound_CoreStatements_FlagImmersions_LogIdealNonpos
import Theorems.hex_0a.hex_c1.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_bad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF
open RootFieldNumerics.RF.Num

theorem RootFieldNumerics.RF.Num.exists_primes (bad : Finset ℕ) (hb : ∀ ℓ ∈ bad, ℓ.Prime) :
    ∃ B : Finset Nat.Primes, (∀ ℓ, ℓ ∈ B ↔ (ℓ : ℕ) ∈ bad) ∧ ∀ G : ℕ → ℝ, ∑ ℓ ∈ bad, G ℓ = ∑ ℓ ∈ B, G ℓ := by sorry
