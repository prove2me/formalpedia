-- Prove2me | Theorems.hex_f0.hex_b1.Thm_PI_SchurPlaces_LeviLA_Uw
-- name    : PI.SchurPlaces.LeviLA.Uw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:24:50.992633+00:00
-- url     : https://prove2.me/theorems/f0b10bf3-8e5c-582a-9ce1-6e4abdf10e10
-- title:
--   Levi LA: Uw
-- statement:
--   The Levi LA construction uses the Uw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L285-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L285-L303

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
variable {U}

theorem PI.SchurPlaces.LeviLA.Uw (H : Frame ε e f z w) (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * U = Formalism.REAL.Jm ε)
    (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) (b : Fin k) :
    (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b - uu (ε := ε) U w b ∈ Xs e := by sorry
