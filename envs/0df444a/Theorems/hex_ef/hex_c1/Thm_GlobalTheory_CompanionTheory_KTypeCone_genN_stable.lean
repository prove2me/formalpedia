-- Prove2me | Theorems.hex_ef.hex_c1.Thm_GlobalTheory_CompanionTheory_KTypeCone_genN_stable
-- name    : GlobalTheory.CompanionTheory.KTypeCone.genN_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:48.674356+00:00
-- url     : https://prove2.me/theorems/efc16e8e-7709-5694-9ad2-f818b205f969
-- title:
--   KType Cone: gen N stable
-- statement:
--   The KType Cone construction uses the gen N stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L353-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L353-L356

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)

theorem GlobalTheory.CompanionTheory.KTypeCone.genN_stable {A : Subalgebra ℂ (Module.End ℂ V × Module.End ℂ W)} {z y : 𝐘}
    {q : Module.End ℂ V × Module.End ℂ W} (hq : q ∈ A) (hy : y ∈ genN A z) : dsum q y ∈ genN A z := by sorry
