-- Prove2me | Theorems.hex_e7.hex_26.Thm_GlobalTheory_MatchCompare_pow_red
-- name    : GlobalTheory.MatchCompare.pow_red
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:09:59.082585+00:00
-- url     : https://prove2.me/theorems/e7265410-7edd-52fa-a554-2747f9ff91b7
-- title:
--   Match Compare: pow red
-- statement:
--   The Match Compare construction uses the pow red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdditiveCharacterOneNe.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdditiveCharacterOneNe.lean#L52-L60

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_8d.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_LocalOrderMatrix
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_88.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdditiveCharacterOneNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.MatchCompare
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open GlobalTheory.IndefiniteRowSideFullHecke.LocalOrderMatrix
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem GlobalTheory.MatchCompare.pow_red (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (n : ℕ) :
    IntAt P ((q : E) ^ (n + 1)) ∧ redP P ((q : E) ^ (n + 1)) = 0 := by sorry
