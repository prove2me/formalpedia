-- Prove2me | Theorems.hex_f6.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_lint_unionFd
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.lint_unionFd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:21:43.427568+00:00
-- url     : https://prove2.me/theorems/f665114d-b9a3-5ae5-a8fa-6a2b9bb5de5a
-- title:
--   IL: lint union Fd
-- statement:
--   The IL construction uses the lint union Fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L103-L113

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.lint_unionFd {M La : AddSubgroup (VC D N N')} [Countable La]
    [Fintype (La ⧸ M.addSubgroupOf La)]
    {s : Set (VC D N N')} (hs : IsAddFundamentalDomain La s volume) (f : VC D N N' → ℝ≥0∞)
    (hf : ∀ g : La, ∀ x, f (g +ᵥ x) = f x) :
    ∫⁻ x in unionFd M La s, f x =
      (Fintype.card (La ⧸ M.addSubgroupOf La) : ℝ≥0∞) * ∫⁻ x in s, f x := by sorry
