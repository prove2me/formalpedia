-- Prove2me | Theorems.hex_fc.hex_b2.Thm_PositivityTheory_UnitaryDecomposition_DecB_dec_hpk
-- name    : PositivityTheory.UnitaryDecomposition.DecB.dec_hpk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T17:39:03.707975+00:00
-- url     : https://prove2.me/theorems/fcb29ec6-39a2-5930-b6df-25139054a199
-- title:
--   Dec B: dec hpk
-- statement:
--   The Dec B construction uses the dec hpk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/UnitaryDecompositionExists.lean#L178-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/UnitaryDecompositionExists.lean#L178-L188

import Definitions.hex_aa.hex_fd.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_ExtensionFixesSmoothVectors
import Definitions.hex_71.hex_7b.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_UnitaryDecompositionExists
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.DecB
open CompanionTheory.Zuck PositivityTheory.UnitaryDecomposition.DecA BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam IsCayleyU)
open Formalism.REAL (Jm UJ)
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem PositivityTheory.UnitaryDecomposition.DecB.dec_hpk (hk : 1 ≤ k) (lam : Fin (2 * r + k + 1) → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Mx k r → (H →L[ℂ] H)) {P : Mx k r} (hP : IsCayleyU k r ε P) (hl : IsHCParam lam) (hπ : Formalism.MainNotions.S.IsDS ε lam π)
    (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam (200 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)) : Nonempty (Dec ε lam π) := by sorry
