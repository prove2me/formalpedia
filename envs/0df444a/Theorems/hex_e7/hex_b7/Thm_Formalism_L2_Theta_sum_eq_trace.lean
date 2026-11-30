-- Prove2me | Theorems.hex_e7.hex_b7.Thm_Formalism_L2_Theta_sum_eq_trace
-- name    : Formalism.L2.Theta.sum_eq_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:22:23.526565+00:00
-- url     : https://prove2.me/theorems/e7b7ef8c-918e-53c6-ab1c-72966415ec9d
-- title:
--   Theta: sum eq trace
-- statement:
--   The Theta construction uses the sum eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L17-L27

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] (c : R →+* R) {n m : ℕ}

theorem Formalism.L2.Theta.sum_eq_trace (J : Matrix (Fin n) (Fin n) R) (K : Matrix (Fin m) (Fin m) R) (x y : Matrix (Fin n) (Fin m) R) :
    ∑ i, ∑ j, ∑ k, ∑ l, c (x i j) * J k i * K j l * y k l = ((x.map c)ᵀ * Jᵀ * y * Kᵀ).trace := by sorry
