-- Prove2me | Theorems.hex_f0.hex_46.Thm_GlobalTheory_CompanionTheory_UnramDual_isIntegral_of_basis
-- name    : GlobalTheory.CompanionTheory.UnramDual.isIntegral_of_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:06.207071+00:00
-- url     : https://prove2.me/theorems/f0464f43-f5a2-5478-be1e-720fa899943a
-- title:
--   Unram Dual: is Integral of basis
-- statement:
--   The Unram Dual construction uses the is Integral of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L95-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L95-L119

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
noncomputable section
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E]

theorem GlobalTheory.CompanionTheory.UnramDual.isIntegral_of_basis {n : Type} [Fintype n] (b : Module.Basis n k E)
    (hbi : ∀ i, b i ∈ intO E) (hbr : ∀ x : E, x ∈ intO E ↔ ∀ i, b.repr x i ∈ intO k)
    {x : E} (hx : valuation E x ≤ 1) : IsIntegral 𝒪[k] x := by sorry
