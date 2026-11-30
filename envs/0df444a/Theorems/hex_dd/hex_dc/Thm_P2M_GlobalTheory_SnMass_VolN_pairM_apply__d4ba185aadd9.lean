-- Prove2me | Theorems.hex_dd.hex_dc.Thm_P2M_GlobalTheory_SnMass_VolN_pairM_apply__d4ba185aadd9
-- name    : P2M_GlobalTheory_SnMass_VolN_pairM_apply__d4ba185aadd9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:51.924048+00:00
-- url     : https://prove2.me/theorems/dddcba39-2cbe-5f39-8504-d698bb2c4a17
-- title:
--   P2 M Global Theory Sn Mass Vol N pair M apply  d4ba185aadd9: P2 M Global Theory Sn Mass Vol N pair M apply  d4ba185aadd9
-- statement:
--   The P2 M Global Theory Sn Mass Vol N pair M apply  d4ba185aadd9 construction uses the P2 M Global Theory Sn Mass Vol N pair M apply  d4ba185aadd9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L69-L77

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)

theorem P2M_GlobalTheory_SnMass_VolN_pairM_apply__d4ba185aadd9 {a b : Type} [Fintype a] [Fintype b]
    (P' : Matrix (Fin n) b E) (P : Matrix (Fin n) a E)
    (i : a) (j : b) :
    _root_.GlobalTheory.SgAlg.pairM σ J P' P i j =
      _root_.GlobalTheory.SgAlg.form σ J (fun l => P' l j) (fun l => P l i) := by sorry

alias «GlobalTheory».«SnMass».«VolN».«pairM_apply'» := P2M_GlobalTheory_SnMass_VolN_pairM_apply__d4ba185aadd9
