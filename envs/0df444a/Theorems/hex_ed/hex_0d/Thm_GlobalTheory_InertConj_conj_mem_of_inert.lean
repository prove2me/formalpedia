-- Prove2me | Theorems.hex_ed.hex_0d.Thm_GlobalTheory_InertConj_conj_mem_of_inert
-- name    : GlobalTheory.InertConj.conj_mem_of_inert
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:24:28.365151+00:00
-- url     : https://prove2.me/theorems/ed0de020-b2f9-533e-a121-78c3448f92f8
-- title:
--   Inert Conj: conj mem of inert
-- statement:
--   The Inert Conj construction uses the conj mem of inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsComplexConjIsometryInertCompletion.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsComplexConjIsometryInertCompletion.lean#L12-L26

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_8c.hex_de.Def_Formalism_SatakeDualWeyl_StatementG
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Definitions.hex_ad.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplexConjIsometryInertCompletion
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SelfDualGenus
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.InertConj

theorem GlobalTheory.InertConj.conj_mem_of_inert {E : Type} [Field E] [NumberField E] [IsCMField E]
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))} {P : HeightOneSpectrum (𝓞 E)}
    (h : IsInertAt (maximalRealSubfield E) E v P) {x : 𝓞 E} (hx : x ∈ P.asIdeal) :
    IsCMField.ringOfIntegersComplexConj E x ∈ P.asIdeal := by sorry
