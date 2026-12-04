-- Prove2me | Theorems.hex_db.hex_9c.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_corner_mul_le
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.corner_mul_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:51:53.795253+00:00
-- url     : https://prove2.me/theorems/db9cdf86-c314-5bae-be04-bb5712582963
-- title:
--   Shell Group: corner mul le
-- statement:
--   The Shell Group construction uses the corner mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylCellShellIsOpenCompactSubgroup.lean#L182-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylCellShellIsOpenCompactSubgroup.lean#L182-L192

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {a m a' : Fin n} {σ : L →+* L}

theorem GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.corner_mul_le (ham : m.val = a.val + 1) (hma : a'.val = m.val + 1) (harev : a.rev = a') (ha'rev : a'.rev = a)
    (hmrev : m.rev = m) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) {X Y : GL (Fin n) L} (hX : X ∈ GU σ n)
    (hY : Y ∈ GU σ n) (hB : InBlock a a' X) (hBi : InBlock a a' X⁻¹) (hC : InBlock a a' Y) (hCi : InBlock a a' Y⁻¹)
    {e : WithZero (Multiplicative ℤ)} (hx : Valued.v ((X : Matrix (Fin n) (Fin n) L) a a') ≤ e)
    (hy : Valued.v ((Y : Matrix (Fin n) (Fin n) L) a a') ≤ e) :
    Valued.v (((X * Y : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a') ≤ e := by sorry
