-- Prove2me | Theorems.hex_e3.hex_df.Thm_GlobalTheory_PencilDiscDeg_totalDegree_disc_le
-- name    : GlobalTheory.PencilDiscDeg.totalDegree_disc_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:55:33.966525+00:00
-- url     : https://prove2.me/theorems/e3df81c8-4cfa-521c-8eee-91724e297577
-- title:
--   Pencil Disc Deg: total Degree disc le
-- statement:
--   The Pencil Disc Deg construction uses the total Degree disc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreePencilLineDiscriminantLe.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreePencilLineDiscriminantLe.lean#L128-L135

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreePencilLineDiscriminantLe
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
open MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.HSChoice GlobalTheory.PencilDisc
open GlobalTheory GlobalTheory.PencilDiscDeg
variable {F : Type} [Field F] {σ : Type}

theorem GlobalTheory.PencilDiscDeg.totalDegree_disc_le (F : Type) [Field F] (D N δ : ℕ) (f : MvPolynomial (Fin (D + 1) × Fin N) F)
    (hf : IsMultiHomogeneous (fun _ => δ) f) (ξ₀ ξ₁ : Fin N → F) :
    (disc δ (fun i j => (X (i, j) : MvPolynomial (Fin D × Fin N) F))
      (fun j => C (ξ₀ j)) (fun j => C (ξ₁ j)) f).totalDegree ≤ 2 * D * δ ^ 2 := by sorry
