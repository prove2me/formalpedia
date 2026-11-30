-- Prove2me | Theorems.hex_f3.hex_55.Thm_GlobalTheory_DualPairCheck_inv_small
-- name    : GlobalTheory.DualPairCheck.inv_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:26:14.728728+00:00
-- url     : https://prove2.me/theorems/f355a66c-d5a0-55dc-af72-e8050ed4ee36
-- title:
--   Dual Pair Check: inv small
-- statement:
--   The Dual Pair Check construction uses the inv small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L56-L66

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualPairCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A : Type} [CommRing A] {m n : ℕ}

theorem GlobalTheory.DualPairCheck.inv_small (σ : A →+* A) (hσ : ∀ a, σ (σ a) = a) (P g : Matrix (Fin m) (Fin m) A)
    (Q h : Matrix (Fin n) (Fin n) A) (hg : (g.map σ)ᵀ * P * g = P) (hh : (h.map σ)ᵀ * Q * h = Q)
    (x y : Matrix (Fin m) (Fin n) A) :
    ((g.map σ * x * hᵀ).map σ * Q * (g.map σ * y * hᵀ)ᵀ * P).trace = (x.map σ * Q * yᵀ * P).trace := by sorry
