-- Prove2me | Theorems.hex_fd.hex_3a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_smul_eq_zero_of_aeval_prod
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.smul_eq_zero_of_aeval_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:22:13.788453+00:00
-- url     : https://prove2.me/theorems/fd3a6931-c798-5147-9213-a1eade2ae711
-- title:
--   Frobenius Power Series: smul eq zero of aeval prod
-- statement:
--   The Frobenius Power Series construction uses the smul eq zero of aeval prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulEqZeroOfAevalProd.lean#L36-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulEqZeroOfAevalProd.lean#L36-L88

import Mathlib
import Definitions.hex_95.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulEqZeroOfAevalProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Polynomial

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.smul_eq_zero_of_aeval_prod {O : Type*} [CommRing O] [IsDomain O] {V : Type*} [AddCommGroup V] [Module O V]
    (T : Module.End O V) (S₁ S₂ : Finset ℤ) (c : ℤ → O) (d : O) (x : V)
    (hdisj : Disjoint S₁ S₂) (hinj : Set.InjOn c (↑(S₁ ∪ S₂) : Set ℤ))
    (h₁ : aeval T (∏ m ∈ S₁, (X - C (c m))) x = 0)
    (h₂ : aeval T (∏ m ∈ S₂, (X - C (c m))) x = 0)
    (hd : ∀ m ∈ S₁, ((∏ m' ∈ S₁.erase m, (c m - c m')) * ∏ m' ∈ S₂, (c m - c m')) ∣ d) :
    d • x = 0 := by sorry
