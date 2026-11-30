-- Prove2me | Theorems.hex_ee.hex_66.Thm_GlobalTheory_IdemImage_add_int
-- name    : GlobalTheory.IdemImage.add_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:45.218309+00:00
-- url     : https://prove2.me/theorems/ee6697e2-8893-53f2-baa9-3269ed230abf
-- title:
--   Idem Image: add int
-- statement:
--   The Idem Image construction uses the add int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogarithmicGroupLawSplitByIdempotent.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogarithmicGroupLawSplitByIdempotent.lean#L80-L85

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_b6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntInv
import Definitions.hex_b9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmicGroupLawSplitByIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IdemImage
open MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.IdemImage.add_int {σ : Type} {d : ℕ} (G : LogFGL v d) {x y : Fin d → MvPowerSeries σ C}
    (hx : ∀ a, constantCoeff (x a) = 0) (hy : ∀ a, constantCoeff (y a) = 0)
    (ix : ∀ a, MvIsInt v (x a)) (iy : ∀ a, MvIsInt v (y a)) (b : Fin d) :
    MvIsInt v (subst (Sum.elim x y) (G.F b) : MvPowerSeries σ C) := by sorry
