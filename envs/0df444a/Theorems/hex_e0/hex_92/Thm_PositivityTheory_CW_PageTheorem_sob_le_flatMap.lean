-- Prove2me | Theorems.hex_e0.hex_92.Thm_PositivityTheory_CW_PageTheorem_sob_le_flatMap
-- name    : PositivityTheory.CW.PageTheorem.sob_le_flatMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:32.151497+00:00
-- url     : https://prove2.me/theorems/e092a174-bf97-5848-9c2a-da5f13438a72
-- title:
--   Page Theorem: sob le flat Map
-- statement:
--   The Page Theorem construction uses the sob le flat Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L58-L63

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.PageTheorem
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem PositivityTheory.CW.PageTheorem.sob_le_flatMap (f : ℕ → List (List (Mx n))) (w : H) {i k : ℕ} (hik : i ≤ k) :
    sobNorm σ (f i) w ≤ sobNorm σ ((List.range (k + 1)).flatMap f) w := by sorry
