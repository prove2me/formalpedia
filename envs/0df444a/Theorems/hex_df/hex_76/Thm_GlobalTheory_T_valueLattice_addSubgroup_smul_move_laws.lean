-- Prove2me | Theorems.hex_df.hex_76.Thm_GlobalTheory_T_valueLattice_addSubgroup_smul_move_laws
-- name    : GlobalTheory.T.valueLattice_addSubgroup_smul_move_laws
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:33:07.088672+00:00
-- url     : https://prove2.me/theorems/df76aecb-b6a1-4dcc-a907-3ac36e08018b
-- title:
--   T: value Lattice add Subgroup smul move laws
-- statement:
--   The T construction uses the value Lattice add Subgroup smul move laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLawsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLawsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLawsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valueLattice_addSubgroup_smul_move_laws : ∀ (D : D7) (u : D.what₂.Word) (X : Ch D u) (i : ℕ) (M : PtModel X i) (Co : M.Coord), Co.Ok → ∀ w, OverT X w → ∀ (V : Finset X.A.vT) (p : M.Pt), (0 : M.Val) ∈ Co.valB w V p ∧ (∀ y ∈ Co.valB w V p, ∀ y' ∈ Co.valB w V p, y + y' ∈ Co.valB w V p) ∧ (∀ r ∈ Ow D w, ∀ y ∈ Co.valB w V p, D.what₂.embLL r • y ∈ Co.valB w V p) ∧ ∀ (g : M.G), ∀ y ∈ Co.valB w V p, M.act g y ∈ Co.valB w V (g • p) := by sorry
