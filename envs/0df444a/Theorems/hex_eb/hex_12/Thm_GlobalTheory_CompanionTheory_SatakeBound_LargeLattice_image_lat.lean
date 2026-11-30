-- Prove2me | Theorems.hex_eb.hex_12.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_image_lat
-- name    : GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.image_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:00.297843+00:00
-- url     : https://prove2.me/theorems/eb12e82d-c32b-51e2-a4a1-79983411a9e6
-- title:
--   Large Lattice: image lat
-- statement:
--   The Large Lattice construction uses the image lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L166-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L166-L175

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.image_lat {m M : ℕ} (h : GL (Fin m) F)
    (h₁ : ∀ a b, (h : Matrix (Fin m) (Fin m) F) a b ∈ 𝒪[F])
    (h₂ : ∀ a b, ((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a b ∈ 𝒪[F]) :
    (fun x => (h : Matrix (Fin m) (Fin m) F) *ᵥ x) '' lat F m M = lat F m M := by sorry
