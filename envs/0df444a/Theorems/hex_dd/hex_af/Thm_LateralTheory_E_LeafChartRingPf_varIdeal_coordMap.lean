-- Prove2me | Theorems.hex_dd.hex_af.Thm_LateralTheory_E_LeafChartRingPf_varIdeal_coordMap
-- name    : LateralTheory.E.LeafChartRingPf.varIdeal_coordMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:28:53.629125+00:00
-- url     : https://prove2.me/theorems/ddaf0854-d5de-54bf-8f19-b814f8f3293b
-- title:
--   Leaf Chart Ring Pf: var Ideal coord Map
-- statement:
--   The Leaf Chart Ring Pf construction uses the var Ideal coord Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartRingPf.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartRingPf.lean#L35-L40

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafChartRingPf
open MvPolynomial

theorem LateralTheory.E.LeafChartRingPf.varIdeal_coordMap {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {d e : ℕ} (g : B)
    (y : Fin e → B) (t : Fin d → B) :
    LateralTheory.E.t_E6Cut.varIdeal (coordMap (A := A) g y t) =
      Ideal.span (Set.range fun j => algebraMap B (Localization.Away g) (t j)) := by sorry
