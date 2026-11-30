-- Prove2me | Theorems.hex_f8.hex_4c.Thm_GlobalTheory_TamOne_intLocConj_intLocConj
-- name    : GlobalTheory.TamOne.intLocConj_intLocConj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:59:06.175624+00:00
-- url     : https://prove2.me/theorems/f84c32c0-87d9-5cec-9ffe-4e4d6777f0e4
-- title:
--   Tam One: int Loc Conj int Loc Conj
-- statement:
--   The Tam One construction uses the int Loc Conj int Loc Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntLocConjIntLocConj.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntLocConjIntLocConj.lean#L90-L97

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix GlobalTheory.AdelicU
open scoped TensorProduct
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TamOne.intLocConj_intLocConj (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (z : intLoc (maximalRealSubfield E) E v) : intLocConj v (intLocConj v z) = z := by sorry
