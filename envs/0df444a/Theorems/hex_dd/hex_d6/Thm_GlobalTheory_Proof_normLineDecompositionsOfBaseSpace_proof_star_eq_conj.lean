-- Prove2me | Theorems.hex_dd.hex_d6.Thm_GlobalTheory_Proof_normLineDecompositionsOfBaseSpace_proof_star_eq_conj
-- name    : GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.star_eq_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:40:56.444648+00:00
-- url     : https://prove2.me/theorems/ddd65209-6bbe-56d8-8871-19b4955f04c9
-- title:
--   norm Line Decompositions Of Base Space proof: star eq conj
-- statement:
--   The norm Line Decompositions Of Base Space proof construction uses the star eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLineDecompositionsOfBaseSpaceProof.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLineDecompositionsOfBaseSpaceProof.lean#L12-L19

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_07.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLineDecompositionsOfBaseSpaceProof
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents

theorem GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.star_eq_conj (D : D7) (x : D.host.E) : star x = D.host.conj x := by sorry
