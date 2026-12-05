-- Prove2me | Theorems.hex_e5.hex_68.Thm_GlobalTheory_ColumnClassLog_fibre_bound_le
-- name    : GlobalTheory.ColumnClassLog.fibre_bound_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T22:50:09.597496+00:00
-- url     : https://prove2.me/theorems/e5686fa4-453d-5421-af13-36802f10cdcf
-- title:
--   Column Class Log: fibre bound le
-- statement:
--   The Column Class Log construction uses the fibre bound le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogClassNumberAtLe.lean#L63-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogClassNumberAtLe.lean#L63-L84

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_9c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetDecoSetLatticeReps
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMovePreservingLocalParts
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogClassNumberAtLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
open GlobalTheory GlobalTheory.ColumnClassLog

theorem GlobalTheory.ColumnClassLog.fibre_bound_le {X : Fields} {Pr : Primes X} (hP : Pr.Ok) (u : Pr.Word) (n : ℕ) (hn : 1 ≤ n)
    (SG : Finset (HeightOneSpectrum (𝓞 X.E))) (hSG : SG = Pr.vGs) :
    (∏ P ∈ Pr.vT u, Ideal.absNorm P.asIdeal ^ n) * ∏ w ∈ SG, Ideal.absNorm w.asIdeal ^ (n * n) ≤
      (Pr.g 0 * Pr.g 1 * Pr.T u) ^ (X.f * (n * n)) := by sorry
