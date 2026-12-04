-- Prove2me | Theorems.hex_fc.hex_51.Thm_GlobalTheory_OpenChrRam_inv_natCast_mem
-- name    : GlobalTheory.OpenChrRam.inv_natCast_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:46:20.358736+00:00
-- url     : https://prove2.me/theorems/fc51a431-cf34-573f-8ad8-e6265da89a10
-- title:
--   Open Chr Ram: inv nat Cast mem
-- statement:
--   The Open Chr Ram construction uses the inv nat Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertAtLeCongN.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertAtLeCongN.lean#L12-L22

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open TensorProduct Formalism.UG Formalism.UG.P
open GlobalTheory GlobalTheory.OpenChrRam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.OpenChrRam.inv_natCast_mem (v : HeightOneSpectrum (𝓞 F)) (N : ℕ) (hN : (N : 𝓞 F) ∉ v.asIdeal) :
    (N : v.adicCompletion F) ≠ 0 ∧ (N : v.adicCompletion F)⁻¹ ∈ v.adicCompletionIntegers F := by sorry
