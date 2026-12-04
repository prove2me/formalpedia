-- Prove2me | Theorems.hex_eb.hex_57.Thm_GlobalTheory_Mem_Col2_IdxEx_nfMat_eq_qnf
-- name    : GlobalTheory.Mem.Col2.IdxEx.nfMat_eq_qnf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:09:44.438189+00:00
-- url     : https://prove2.me/theorems/eb57a1aa-8c64-5dc9-bfbf-f67dea56e87d
-- title:
--   Idx Ex: nf Mat eq qnf
-- statement:
--   The Idx Ex construction uses the nf Mat eq qnf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeNormalFormViaMatrix.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeNormalFormViaMatrix.lean#L11-L24

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ToLinNfMatEqSumNfGen
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormViaMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal

theorem GlobalTheory.Mem.Col2.IdxEx.nfMat_eq_qnf {E : Type} [Field E] (n c : ℕ) (q : E) (e : Fin c → ℤ) (z : Fin n → E) :
    nfMat n c q e z = GlobalTheory.QNF.nfMat n c q e z := by sorry
