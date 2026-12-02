-- Prove2me | Theorems.hex_f0.hex_1b.Thm_GlobalTheory_CuspSecFin_exists_finset_vanishing
-- name    : GlobalTheory.CuspSecFin.exists_finset_vanishing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:40:43.331976+00:00
-- url     : https://prove2.me/theorems/f01b5644-b8cc-5568-8148-43202e7fde8a
-- title:
--   Cusp Sec Fin: exists finset vanishing
-- statement:
--   The Cusp Sec Fin construction uses the exists finset vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteDimensionalOfLeHolSub.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteDimensionalOfLeHolSub.lean#L22-L36

import Mathlib
import Definitions.hex_88.hex_fa.Def_Formalism_LocalToGlobal_ProjectiveLattices_JFDFree
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFirstMinimumLowerBoundNearMax
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_34.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteDimensionalOfLeHolSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.PjFree
open GlobalTheory GlobalTheory.CuspSecFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.CuspSecFin.exists_finset_vanishing (X : Data E r) (la : Wt X.Ψ r) (hX : ∃ Y : DataX E r, Y.toData = X) :
    ∃ N : Finset (Frame X.Ψ r), ∀ P ∈ X.SS la, (∀ y ∈ N, P y = 0) → ∀ x ∈ X.dom, P x = 0 := by sorry
