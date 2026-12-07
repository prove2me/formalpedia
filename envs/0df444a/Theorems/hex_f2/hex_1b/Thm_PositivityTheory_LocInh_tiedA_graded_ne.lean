-- Prove2me | Theorems.hex_f2.hex_1b.Thm_PositivityTheory_LocInh_tiedA_graded_ne
-- name    : PositivityTheory.LocInh.tiedA_graded_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:03.921898+00:00
-- url     : https://prove2.me/theorems/f21b0e1e-c8e1-5e8c-94cc-1fe45c92a4dc
-- title:
--   Loc Inh: tied A graded ne
-- statement:
--   The Loc Inh construction uses the tied A graded ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L63-L69

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
variable (K : IntermediateField ℚ_[l] (PadicAlgCl l))
variable [FiniteDimensional ℚ_[l] K]

theorem PositivityTheory.LocInh.tiedA_graded_ne {i : ℤ} (hi : i ≠ 0) {x : Per6.BdR l}
    (hxi : x ∈ IsPerfectoidField.fil ℂ_[l] l i)
    (hx : ∀ σ : Gal(PadicAlgCl l/K), σ • x - x ∈ IsPerfectoidField.fil ℂ_[l] l (i + 1)) :
    x ∈ IsPerfectoidField.fil ℂ_[l] l (i + 1) := by sorry
