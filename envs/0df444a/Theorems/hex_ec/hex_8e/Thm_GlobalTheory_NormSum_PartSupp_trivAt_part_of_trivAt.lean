-- Prove2me | Theorems.hex_ec.hex_8e.Thm_GlobalTheory_NormSum_PartSupp_trivAt_part_of_trivAt
-- name    : GlobalTheory.NormSum.PartSupp.trivAt_part_of_trivAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:15:47.622227+00:00
-- url     : https://prove2.me/theorems/ec8efdff-9053-56f9-a360-776481c376bb
-- title:
--   Part Supp: triv At part of triv At
-- statement:
--   The Part Supp construction uses the triv At part of triv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuppInertUnitaryAdelicPointComponentAtPrimes.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuppInertUnitaryAdelicPointComponentAtPrimes.lean#L18-L25

import Mathlib
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_9e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppInertUnitaryAdelicPointComponentAtPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.PartSupp
open Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum.VacInt

theorem GlobalTheory.NormSum.PartSupp.trivAt_part_of_trivAt (D : Formalism.BasicNotions.D7) {N : ℕ} (P : ℕ → Prop) (g : GA D N) {q : ℕ}
    (h : TrivAt D q (g : GL (Fin N) (AE D))) : TrivAt D q (part D P g : GL (Fin N) (AE D)) := by sorry
