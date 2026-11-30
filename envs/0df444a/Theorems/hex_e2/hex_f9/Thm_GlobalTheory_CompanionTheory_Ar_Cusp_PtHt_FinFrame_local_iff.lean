-- Prove2me | Theorems.hex_e2.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_local_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.local_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:49:24.60126+00:00
-- url     : https://prove2.me/theorems/e2f9e670-6871-590e-aa14-f62bfe1abc19
-- title:
--   Fin Frame: local iff
-- statement:
--   The Fin Frame construction uses the local iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLatticeEigenCompat.lean#L288-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLatticeEigenCompat.lean#L288-L314

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li]
variable {L : Type} [Field L] [NumberField L] {V : Type} [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.local_iff (hξ : IsCptGen ξ) (all : ∀ q : X, genPt ξ ⤳ q) (z : Sp (𝓞 L) ⟶ X) (M : LieModel G ξ Li)
    (ML : LieModel G (spMap (algebraMap (𝓞 L) L) ≫ z) V) (Vl : Lat ξ Li) (𝔭 : PrimeSpectrum (𝓞 L)) {m : ℕ}
    {b : Fin m → Li} {g : Fin m → V} (hb : Vl.IsFrameAt b ⟨z 𝔭, all _⟩)
    (hg : ∀ k, M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) (b k) (ML.pt (g k))) (x : V) :
    x ∈ Submodule.span (𝓞 L) {x | ∃ s ∉ 𝔭.asIdeal, s • x ∈ Submodule.span (𝓞 L)
      {x' | ∃ e ∈ Vl ⟨z 𝔭, all _⟩, M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e (ML.pt x')}} ↔
    ∃ t ∉ 𝔭.asIdeal, t • x ∈ Submodule.span (𝓞 L) (Set.range g) := by sorry
