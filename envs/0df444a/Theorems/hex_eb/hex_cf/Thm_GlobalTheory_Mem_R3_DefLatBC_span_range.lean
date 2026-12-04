-- Prove2me | Theorems.hex_eb.hex_cf.Thm_GlobalTheory_Mem_R3_DefLatBC_span_range
-- name    : GlobalTheory.Mem.R3.DefLatBC.span_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:48:45.58717+00:00
-- url     : https://prove2.me/theorems/ebcfee6c-09c2-58bf-8909-06278299545e
-- title:
--   Def Lat BC: span range
-- statement:
--   The Def Lat BC construction uses the span range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L150-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L150-L165

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K']

theorem GlobalTheory.Mem.R3.DefLatBC.span_range (φ : K →+* K') {n n' : ℕ} (C : Matrix (Fin n') (Fin n) K') :
    Submodule.span K' ((fun x : Fin n → K => C *ᵥ (fun k => φ (x k))) '' ((⊤ : Submodule K (Fin n → K)) : Set (Fin n → K))) =
      LinearMap.range C.mulVecLin := by sorry
