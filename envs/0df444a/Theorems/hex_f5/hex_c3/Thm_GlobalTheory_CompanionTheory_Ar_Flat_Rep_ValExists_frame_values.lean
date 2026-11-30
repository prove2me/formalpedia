-- Prove2me | Theorems.hex_f5.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_frame_values
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists.frame_values
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:15:45.694624+00:00
-- url     : https://prove2.me/theorems/f5c3855b-4814-5d81-802a-a640e89acb8c
-- title:
--   Val Exists: frame values
-- statement:
--   The Val Exists construction uses the frame values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComponentPointCmEigenFrame.lean#L50-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComponentPointCmEigenFrame.lean#L50-L150

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_b7.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VectorsAtComplexPoint
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_d0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Rep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
variable {Ω F V ER : Type} [Field Ω] [Field F] [AddCommGroup V] [Module Ω V] [AddCommGroup ER] [Module F ER]
  {A : Subring Ω} {L : Submodule A V}

theorem GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists.frame_values {O I : Type} (ev : L →+ ER) (hev : ∀ a : A, ∃ r : F, ∀ e : L, ev (a • e) = r • ev e)
    (hspan : Submodule.span F (Set.range ev) = ⊤) {g : ℕ} (hER : Module.finrank F ER = g)
    (c : Fin g → L) (hcli : LinearIndependent Ω fun i => (c i : V))
    (hcL : ∀ e : L, e ∈ Submodule.span A (Set.range c))
    (S : I → Finset (Fin g)) (hcov : ∀ i, ∃ s, i ∈ S s)
    (T : O → (ER →ₗ[F] ER)) (χ : I → O → F)
    (hT : ∀ s, ∀ i ∈ S s, ∀ a, T a (ev (c i)) = χ s a • ev (c i))
    (hχ : ∀ s t, s ≠ t → ∃ a, χ s a ≠ χ t a) (s₀ : I) {n : ℕ} (b : Fin n → L)
    (hbli : LinearIndependent Ω fun i => (b i : V))
    (hbs : Submodule.span A (Set.range fun i => (b i : V)) =
      Submodule.span A ((fun i => (c i : V)) '' (S s₀ : Set (Fin g)))) :
    LinearIndependent F (fun i => ev (b i)) ∧
      ∀ w, (∀ a, T a w = χ s₀ a • w) → w ∈ Submodule.span F (Set.range fun i => ev (b i)) := by sorry
