-- Prove2me | Theorems.hex_db.hex_a2.Thm_GlobalTheory_ConjRegroup_range_conj
-- name    : GlobalTheory.ConjRegroup.range_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:25.980141+00:00
-- url     : https://prove2.me/theorems/dba2acbd-8bd8-528b-b579-abc672cf9845
-- title:
--   Conj Regroup: range conj
-- statement:
--   The Conj Regroup construction uses the range conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosets.lean#L54-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosets.lean#L54-L74

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_d8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumEqFinsumConjugacyClassesCentraliserCosets
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.ConjRegroup

theorem GlobalTheory.ConjRegroup.range_conj {H : Type} [Group H] (c : TwCl (MonoidHom.id H)) :
    Set.range (fun δ : H ⧸ twCent (MonoidHom.id H) c.rep =>
      Quotient.out δ * c.rep * (Quotient.out δ)⁻¹)
      = {x | (Quot.mk _ x : TwCl (MonoidHom.id H)) = c} := by sorry
