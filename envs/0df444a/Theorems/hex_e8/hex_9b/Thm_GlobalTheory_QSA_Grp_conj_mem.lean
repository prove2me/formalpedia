-- Prove2me | Theorems.hex_e8.hex_9b.Thm_GlobalTheory_QSA_Grp_conj_mem
-- name    : GlobalTheory.QSA.Grp.conj_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:25:47.885129+00:00
-- url     : https://prove2.me/theorems/e89b1164-bb45-55bd-bb22-44fb2f795eae
-- title:
--   Grp: conj mem
-- statement:
--   The Grp construction uses the conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosureNormOneProductsSubgroupProperties.lean#L142-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosureNormOneProductsSubgroupProperties.lean#L142-L156

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Grp
variable {F : Type} [Field F] [NumberField F] {a b : F}

theorem GlobalTheory.QSA.Grp.conj_mem {ε : AF F} {δ δ' : ℍ[F, a, b]} (hδ : δ * δ' = 1) {x : DA F a b} (hx : x ∈ H0 ε) :
    rat δ * x * rat δ' ∈ H0 ε := by sorry
