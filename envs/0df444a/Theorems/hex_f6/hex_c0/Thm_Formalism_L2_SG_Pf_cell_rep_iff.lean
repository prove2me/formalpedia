-- Prove2me | Theorems.hex_f6.hex_c0.Thm_Formalism_L2_SG_Pf_cell_rep_iff
-- name    : Formalism.L2.SG.Pf.cell_rep_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:55:44.149725+00:00
-- url     : https://prove2.me/theorems/f6c03e1d-c52b-5746-83a1-b192ce00a32c
-- title:
--   Pf: cell rep iff
-- statement:
--   The Pf construction uses the cell rep iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L28-L36

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.cell_rep_iff {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {P : LFlag S r T' → Prop}
    (hC : CellFun Λ F P) {t : TermQ Λ F P} {F₁ F₂ : LFlag S r T'} (h₁ : TermDef.Rep Λ F P t F₁)
    (h₂ : TermDef.Rep Λ F P t F₂) (w : Point E (r + 1)) :
    IsInCell (ZhatOM (ZhatL F F₁)) w ↔ IsInCell (ZhatOM (ZhatL F F₂)) w := by sorry
