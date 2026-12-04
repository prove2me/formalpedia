-- Prove2me | Theorems.hex_f0.hex_d3.Thm_Formalism_L2_Col_free_point_embedding
-- name    : Formalism.L2.Col.free_point_embedding
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:26.275329+00:00
-- url     : https://prove2.me/theorems/f0d36f7e-be11-5c78-a1ac-1b7f0cacbe5f
-- title:
--   Col: free point embedding
-- statement:
--   The Col construction uses the free point embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L161-L163

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n' n c : ℕ}

theorem Formalism.L2.Col.free_point_embedding (y : HomE E n' n) (t : Loc.FC n' (c + 1) n c → E) (v : Sp E n') :
    Loc.xx1 y t (Loc.inX E n' (c + 1) v) = Loc.inX E n c (y v) := by sorry
