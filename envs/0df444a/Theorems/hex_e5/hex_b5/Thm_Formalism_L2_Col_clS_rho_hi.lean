-- Prove2me | Theorems.hex_e5.hex_b5.Thm_Formalism_L2_Col_clS_rho_hi
-- name    : Formalism.L2.Col.clS_rho_hi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:26:42.948122+00:00
-- url     : https://prove2.me/theorems/e5b5f4cb-9033-57db-b347-69523d711714
-- title:
--   Col: cl S rho hi
-- statement:
--   The Col construction uses the cl S rho hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L133-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L133-L142

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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

theorem Formalism.L2.Col.clS_rho_hi {r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))} (hr : Loc.R1cond E n' (c + 1) r) (s s' : Fin (n' + (c + 1)))
    (hs : n' ≤ s.1) (h : s.1 ≤ s'.1) : r (Pi.single s 1) s' = if s' = s then 1 else 0 := by sorry
