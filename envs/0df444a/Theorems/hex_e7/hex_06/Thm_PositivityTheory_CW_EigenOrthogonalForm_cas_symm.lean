-- Prove2me | Theorems.hex_e7.hex_06.Thm_PositivityTheory_CW_EigenOrthogonalForm_cas_symm
-- name    : PositivityTheory.CW.EigenOrthogonalForm.cas_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:03.201251+00:00
-- url     : https://prove2.me/theorems/e7068202-dcf3-5a60-a559-1f775d780387
-- title:
--   Eigen Orthogonal Form: cas symm
-- statement:
--   The Eigen Orthogonal Form construction uses the cas symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SeminormApproximation.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SeminormApproximation.lean#L11-L18

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_60.hex_b0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SeminormApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary adjSign)
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.EigenOrthogonalForm
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.CW.EigenOrthogonalForm.cas_symm (hu : IsInfUnitary ε E) (x y : V) :
    ⟪casimirK ε E x, y⟫_ℂ = ⟪x, casimirK ε E y⟫_ℂ := by sorry
