-- Prove2me | Theorems.hex_e1.hex_1e.Thm_GlobalTheory_T_lattice_volume_gl_two_translate
-- name    : GlobalTheory.T.lattice_volume_gl_two_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:24.371626+00:00
-- url     : https://prove2.me/theorems/e11e6926-19e0-5d40-9d01-511a1c9409b3
-- title:
--   T: lattice volume gl two translate
-- statement:
--   The T construction uses the lattice volume gl two translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeVolumeGlTwoTranslateStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeVolumeGlTwoTranslateStatement.lean#L11-L13

import Mathlib
import Definitions.hex_cf.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeGlTwoTranslate
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_22.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeGlTwoTranslateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_volume_gl_two_translate : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), Ad3.IsStd ψ → ∀ A : GL (Fin 2) F,
  (Ad3.LFS.vol2 ψ).real {x : Fin 2 → F | ∀ i, ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ x) i ∈ 𝒪[F]} = (modulus ((GeneralLinearGroup.det A : Fˣ) : F) : ℝ)⁻¹ * (Ad3.LFS.vol2 ψ).real {x : Fin 2 → F | ∀ i, x i ∈ 𝒪[F]} := by sorry
