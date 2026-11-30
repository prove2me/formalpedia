-- Prove2me | Theorems.hex_dc.hex_4c.Thm_Auto_aux_finite_dyadic_gaussian_series_integrable
-- name    : Auto.aux_finite_dyadic_gaussian_series_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:07:12.796806+00:00
-- url     : https://prove2.me/theorems/dc4cfaa1-69fe-5d12-a237-5058cfa7df8b
-- title:
--   Auto: aux finite dyadic gaussian series integrable
-- statement:
--   The Auto construction uses the aux finite dyadic gaussian series integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5995-L6062
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5995-L6062

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_finite_dyadic_gaussian_series_integrable
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : ℕ → Fin 2) (j : ℤ) :
    Integrable (fun v : RealPlane =>
      ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v) := by sorry
