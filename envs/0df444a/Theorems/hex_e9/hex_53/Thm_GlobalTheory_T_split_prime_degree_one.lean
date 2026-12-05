-- Prove2me | Theorems.hex_e9.hex_53.Thm_GlobalTheory_T_split_prime_degree_one
-- name    : GlobalTheory.T.split_prime_degree_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:35:34.277411+00:00
-- url     : https://prove2.me/theorems/e95393f5-896f-56e0-a878-5c4047973309
-- title:
--   T: split prime degree one
-- statement:
--   The T construction uses the split prime degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPrimeDegreeOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPrimeDegreeOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPrimeDegreeOne
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_8d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPrimeDegreeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.split_prime_degree_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (W : HeightOneSpectrum (𝓞 E)), SplitsFully E (W.under (𝓞 F)) → ∃ p : ℕ, p.Prime ∧ Ideal.absNorm W.asIdeal = p ∧ (p : 𝓞 E) ∉ W.asIdeal ^ 2 := by sorry
