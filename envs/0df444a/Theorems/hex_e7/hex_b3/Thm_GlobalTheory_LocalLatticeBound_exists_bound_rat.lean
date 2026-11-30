-- Prove2me | Theorems.hex_e7.hex_b3.Thm_GlobalTheory_LocalLatticeBound_exists_bound_rat
-- name    : GlobalTheory.LocalLatticeBound.exists_bound_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:54.16484+00:00
-- url     : https://prove2.me/theorems/e7b3f884-9fea-5db0-8b77-b06bd0c00269
-- title:
--   Local Lattice Bound: exists bound rat
-- statement:
--   The Local Lattice Bound construction uses the exists bound rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsBoundLatLoc.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsBoundLatLoc.lean#L24-L40

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_53.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBoundLatLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocalLatticeBound
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LocalLatticeBound.exists_bound_rat {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ C : ℝ≥0, ∀ x ∈ L, ∀ i, absFin F v ((1 : Fv F v) ⊗ₜ[F] x i) ≤ C := by sorry
