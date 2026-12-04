-- Prove2me | Theorems.hex_f8.hex_a6.Thm_CompanionTheory_Mirab_Restr_finrank_and_whit
-- name    : CompanionTheory.Mirab.Restr.finrank_and_whit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:50:09.799669+00:00
-- url     : https://prove2.me/theorems/f8a68851-01a3-595c-98e9-b1b8ed290bd2
-- title:
--   Restr: finrank and whit
-- statement:
--   The Restr construction uses the finrank and whit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/MirabolicRestriction/MirabolicInduction/CuspidalRestrictsToInduced.lean#L210-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/MirabolicRestriction/MirabolicInduction/CuspidalRestrictsToInduced.lean#L210-L261

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_58.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalWhittaker
import Definitions.hex_3e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_GelfandGraevMultOneHolds
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Definitions.hex_4c.hex_32.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_IndFacts
import Definitions.hex_87.hex_3b.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_CuspidalRestrictsToInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory CompanionTheory.Mirab CompanionTheory.Mirab.Restr
open ReciprocityTheory.Ty.Fin Formalism.L2.SG.GGMirabolic
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem CompanionTheory.Mirab.Restr.finrank_and_whit (ψ₀ : AddChar k ℂ) (hψ : ψ₀ ≠ 1) (ρ : Representation ℂ (GL (Fin d) k) V)
    (hi : ρ.IsIrreducible) (hc : GlobalTheory.FiniteGL.IsCuspidal ρ) :
    (Module.finrank ℂ V : ℂ) = ∏ i ∈ Finset.Ico 1 d, ((Fintype.card k : ℂ) ^ i - 1) ∧
      ∃ L : Module.Dual ℂ V, L ≠ 0 ∧ IsWhit ψ₀ ρ L := by sorry
