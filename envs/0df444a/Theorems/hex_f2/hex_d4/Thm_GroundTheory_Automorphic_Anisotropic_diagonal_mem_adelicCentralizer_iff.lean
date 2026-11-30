-- Prove2me | Theorems.hex_f2.hex_d4.Thm_GroundTheory_Automorphic_Anisotropic_diagonal_mem_adelicCentralizer_iff
-- name    : GroundTheory.Automorphic.Anisotropic.diagonal_mem_adelicCentralizer_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:55.591295+00:00
-- url     : https://prove2.me/theorems/f2d460a5-171c-5d0a-827e-187f0640b12c
-- title:
--   Anisotropic: diagonal mem adelic Centralizer iff
-- statement:
--   The Anisotropic construction uses the diagonal mem adelic Centralizer iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicOrbit.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicOrbit.lean#L101-L111

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ} {m : Type*}

theorem GroundTheory.Automorphic.Anisotropic.diagonal_mem_adelicCentralizer_iff {L : m → Matrix (Fin n) (Fin n) K}
    {γ : GL (Fin n) K} :
    AdelicGLn.diagonal K n γ ∈ adelicCentralizer L ↔
      ∀ k, (γ : Matrix (Fin n) (Fin n) K) * L k = L k * γ := by sorry
