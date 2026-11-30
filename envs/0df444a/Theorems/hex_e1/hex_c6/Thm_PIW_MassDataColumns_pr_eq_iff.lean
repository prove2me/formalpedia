-- Prove2me | Theorems.hex_e1.hex_c6.Thm_PIW_MassDataColumns_pr_eq_iff
-- name    : PIW.MassDataColumns.pr_eq_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:07:12.056129+00:00
-- url     : https://prove2.me/theorems/e1c6a0ab-fc5a-5b2a-82bf-14103f5aec10
-- title:
--   Mass Data Columns: pr eq iff
-- statement:
--   The Mass Data Columns construction uses the pr eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HSubCmp.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HSubCmp.lean#L15-L26

import Definitions.hex_5a.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffFlagC
import Definitions.hex_21.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HSubCmp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MassDataIdxSpl MassDataIdxStIm
open scoped TensorProduct
variable {F E R : Type} [Field F] [Field E] [Algebra F E] [Field R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (θ : R ⊗[F] E ≃ₐ[R] R × R)

theorem PIW.MassDataColumns.pr_eq_iff {m : Type} (v w : m → R ⊗[F] E) : v = w ↔ pr1 θ v = pr1 θ w ∧ pr2 θ v = pr2 θ w := by sorry
