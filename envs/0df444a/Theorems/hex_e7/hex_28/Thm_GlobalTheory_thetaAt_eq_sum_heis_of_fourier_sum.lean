-- Prove2me | Theorems.hex_e7.hex_28.Thm_GlobalTheory_thetaAt_eq_sum_heis_of_fourier_sum
-- name    : GlobalTheory.thetaAt_eq_sum_heis_of_fourier_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:16:10.878755+00:00
-- url     : https://prove2.me/theorems/e728961b-33c6-51f2-ac87-04285de6c83b
-- title:
--   Global Theory: theta At eq sum heis of fourier sum
-- statement:
--   The Global Theory construction uses the theta At eq sum heis of fourier sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ThetaAtEqSumHeisOfFourierSum.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ThetaAtEqSumHeisOfFourierSum.lean#L24-L37

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.thetaAt_eq_sum_heis_of_fourier_sum :
    ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (e : AE D) (Λ : AddSubgroup (WO S T)) (f₀ Φ f : WO S T → ℂ) (Y : Finset (WO S T)) (a : WO S T → ℂ), IsThetaAt ψ (symplO S T) (heisO ψ S T) e Λ 1 f₀ Φ f → (∀ u ∈ Λ, u.map (fun z => e * z) ∈ Λ) → (∀ y ∈ Y, IsHalf (cA D e) y) → (∀ t, Φ t = halfInd e Λ t * ∑ y ∈ Y, a y * ψ (symplO S T t y)) → f = ∑ y ∈ Y, a y • heisO ψ S T y f₀ := by sorry
