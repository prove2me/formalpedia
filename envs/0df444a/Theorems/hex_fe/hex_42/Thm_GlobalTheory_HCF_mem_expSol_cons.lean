-- Prove2me | Theorems.hex_fe.hex_42.Thm_GlobalTheory_HCF_mem_expSol_cons
-- name    : GlobalTheory.HCF.mem_expSol_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:04:01.9368+00:00
-- url     : https://prove2.me/theorems/fe424ee6-a395-53fe-a719-2a163519b563
-- title:
--   HCF: mem exp Sol cons
-- statement:
--   The HCF construction uses the mem exp Sol cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemExpSolCons.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemExpSolCons.lean#L36-L37

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCF

theorem GlobalTheory.HCF.mem_expSol_cons {c : ℂ} {l : List ℂ} {f : ℝ → ℂ} :
    f ∈ expSol (c :: l) ↔ Differentiable ℝ f ∧ (deriv f - c • f) ∈ expSol l := by sorry
